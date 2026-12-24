/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigDefEval
public import Chora.OrigSyntaxEvalFormMainF
public import Chora.OrigFreeInEvalTermBaseF
/-!
# Evaluation of the candidate and step relations
This module connects `origDefAtSF`, `origCandAtSF` and `origStepAtSF` with the
full-ordinal definitions `OrigDefIn`, `OrigCandidates` and `OrigStepSum`.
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
private theorem mem_univCarrier_iff (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M) (k : ℕ) (a : M.Carrier) :
    M.mem a (univCarrier M (origCnf k)) ↔ hDom.val a ∈ origU h (origLevel k) := by
  rw [hDom.val_mem_iff, hDom.univCarrier_val]
  rfl
private theorem vnNat_mem_origU (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M) (k mv : ℕ) :
    vnNat.{0} mv ∈ origU h (origLevel k) := by
  have hnat := M.univ_contains_nat (origCnf k) mv
  rw [mem_univCarrier_iff M hDom k (M.natEmbed mv), hDom.val_natEmbed] at hnat
  exact hnat
theorem origDefAtSF_eval_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (i c m : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true) (hc : WellScopedChoraTerm d c = true)
    (hm : WellScopedChoraTerm d m = true)
    (hw : WellScopedChora d cd (origDefAtSF.{1} i c m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (iv : ℕ) (P : OrigFormula) (mv : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi x env =
      baseObj M.toUniverseModel (M.natEmbed iv))
    (hcv : ChoraEvalTerm M.toUniverseModel c hc x env =
      baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)))
    (hmv : ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed mv)) :
    ChoraEvalWith M.toUniverseModel trPred (origDefAtSF.{1} i c m) hw x env cEnv ↔
      OrigDefIn h iv P mv := by
  unfold origDefAtSF at hw ⊢
  have hsi := wf_andF_left hw
  have hrest := wf_andF_right hw
  have hsc := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hsm := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hExBody := wf_existsF_body hex
  have hUnivW := wf_andF_left hExBody
  have hAllW := wf_andF_right hExBody
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hi1 : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hc1 : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hm1 : WellScopedChoraTerm (d + 1) (liftTerm 1 m) = true :=
    wellScoped_liftTerm 1 hm
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hw hsi hrest x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hsc hrest2 x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsm hex x env cEnv]
  have hmemVn : vnNat.{0} mv ∈ origU h (origLevel iv) :=
    vnNat_mem_origU M hDom iv mv
  constructor
  · rintro ⟨hsiE, hscE, hsmE, hexE⟩
    have hsiV := (stdNatF_eval_cd_export M.toUniverseModel trPred i hsi hi x env cEnv).1 hsiE
    rcases hsiV with ⟨iv0, hiv0⟩
    have hiv0' : iv0 = iv := M.natEmbed_inj (baseObj_injective M.toUniverseModel (hiv0.symm.trans hiv))
    subst iv0
    have hscV := (stdNatF_eval_cd_export M.toUniverseModel trPred c hsc hc x env cEnv).1 hscE
    rcases hscV with ⟨cv0, hcv0⟩
    have hcv0' : cv0 = origMetaCode P :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hcv0.symm.trans hcv))
    subst cv0
    have hsmV := (stdNatF_eval_cd_export M.toUniverseModel trPred m hsm hm x env cEnv).1 hsmE
    rcases hsmV with ⟨mv0, hmv0⟩
    have hmv0' : mv0 = mv := M.natEmbed_inj (baseObj_injective M.toUniverseModel (hmv0.symm.trans hmv))
    subst mv0
    rw [existsF_eval_canon M.toUniverseModel trPred _ hex hExBody x env cEnv] at hexE
    rcases hexE with ⟨u, huE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hExBody hUnivW hAllW x
      (choraPushEnv u env) cEnv] at huE
    rcases huE with ⟨huUniv, huAll⟩
    have huUniv0 : ChoraEvalWith M.toUniverseModel trPred
        (origUnivAtIF.{1} (liftTerm 1 i) (var 0))
        (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) x
        (choraPushEnv u env) Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (origUnivAtIF.{1} (liftTerm 1 i) (var 0))
        (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) hUnivW x
        (choraPushEnv u env) cEnv).1 huUniv
    have hunivE := (origUnivAtIF_eval_nat M hDom.coherent trPred (liftTerm 1 i) (var 0)
      hi1 hvar0 (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) x
      (choraPushEnv u env) Fin.elim0 iv
      (by rw [eval_lift1 M.toUniverseModel i hi1 u x env hi]; exact hiv)).1 huUniv0
    have huval : u = baseObj M.toUniverseModel (univCarrier M (origCnf iv)) := by
      rw [choraEvalTerm_var_zero M.toUniverseModel u x env hvar0] at hunivE
      exact hunivE
    have hAllR := (origDefAllEF_eval_gen_export M.toUniverseModel trPred hcd
      (liftTerm 1 i) (var 0) (liftTerm 1 c) (liftTerm 1 m)
      hi1 hvar0 hc1 hm1 hAllW x (choraPushEnv u env) cEnv iv P (M.natEmbed mv)
      (by rw [eval_lift1 M.toUniverseModel i hi1 u x env hi]; exact hiv)
      (by rw [eval_lift1 M.toUniverseModel c hc1 u x env hc]; exact hcv)
      (by rw [eval_lift1 M.toUniverseModel m hm1 u x env hm]; exact hmv)).1 huAll
    have hR0 := hAllR
    have key : ∀ (env0 : ℕ → ZFSet.{0}), (∀ k, env0 k ∈ origU h (origLevel iv)) →
        ∀ a ∈ origU h (origLevel iv),
          OrigEvalFull h (origLevel iv) P (Function.update env0 0 a) ↔
            a = vnNat.{0} mv := by
      intro env0 henv0 a ha
      let e : ℕ → M.Carrier := fun k => origValPre hDom (env0 k)
      have heval : ∀ k, hDom.val (e k) = env0 k := fun k =>
        origValPre_val hDom (origU_subset_gamma hDom iv (env0 k) (henv0 k))
      let E0 : HigherObj M.Carrier := totalEnvObj M.toUniverseModel e
      have hE0 : TotalEnvMatches M.toUniverseModel E0 e :=
        totalEnvMatches_totalEnvObj M.toUniverseModel e
      have hUF : IsTotalFuncEnvInUSem M.toUniverseModel E0
          (univCarrier M (origCnf iv)) := by
        refine ⟨⟨rfl, totalEnvObj_layer12Like M.toUniverseModel e, ?_, ?_⟩, ?_⟩
        · intro k
          exact ⟨e k, (hE0.2.2 k (e k)).2 rfl⟩
        · intro k y hy
          have hye : y = e k := (hE0.2.2 k y).1 hy
          subst hye
          rw [hDom.val_mem_iff, hDom.univCarrier_val, heval k]
          simpa [origLevel] using henv0 k
        · intro k y1 y2 h1 h2
          exact ((hE0.2.2 k y1).1 h1).trans ((hE0.2.2 k y2).1 h2).symm
      have hE0u : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
          (choraPushEnv u env) = baseObj M.toUniverseModel
            (univCarrier M (origCnf iv)) := by
        rw [choraEvalTerm_var_zero M.toUniverseModel u x env hvar0]
        exact huval
      have hstep := hR0 E0 ⟨univCarrier M (origCnf iv), hE0u, hUF⟩
      let av := origValPre hDom a
      have hav : hDom.val av = a :=
        origValPre_val hDom (origU_subset_gamma hDom iv a ha)
      have hmem : higherMem M.toUniverseModel (baseObj M.toUniverseModel av)
          (ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x (choraPushEnv u env)) := by
        rw [choraEvalTerm_var_zero M.toUniverseModel u x env hvar0, huval]
        change M.mem av (univCarrier M (origCnf iv))
        exact (mem_univCarrier_iff M hDom iv av).2 (by rw [hav]; exact ha)
      have hstep' := hstep av hmem
      rw [origFormAtUpdatedSem_iff_evalFull_export M hDom hcd cEnv hS iv P E0 e av hE0
        (fun j => by rw [mem_univCarrier_iff M hDom iv (e j), heval j]; exact henv0 j)
        ((mem_univCarrier_iff M hDom iv av).2 (by rw [hav]; exact ha))] at hstep'
      have hfun : Function.update (fun k => hDom.val (e k)) 0 (hDom.val av) =
          Function.update env0 0 a := by
        funext k
        by_cases hk : k = 0 <;> simp [Function.update, hk, heval, hav]
      rw [hfun] at hstep'
      have hR : (av = M.natEmbed mv) ↔ (a = vnNat.{0} mv) := by
        constructor
        · intro h
          rw [← hav, h, hDom.val_natEmbed]
        · intro h
          apply hDom.val_injective
          rw [hav, h, hDom.val_natEmbed]
      rw [hR] at hstep'
      exact hstep'
    unfold OrigDefIn
    constructor
    · intro env0 henv0
      refine ⟨vnNat.{0} mv, ⟨hmemVn, (key env0 henv0 _ hmemVn).2 rfl⟩, ?_⟩
      intro b hb
      exact (key env0 henv0 b hb.1).1 hb.2
    · intro env0 henv0
      exact (key env0 henv0 _ hmemVn).2 rfl
  · intro hD
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred i hsi hi x env cEnv).2 ⟨iv, hiv⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred c hsc hc x env cEnv).2
        ⟨origMetaCode P, hcv⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred m hsm hm x env cEnv).2 ⟨mv, hmv⟩
    · rw [existsF_eval_canon M.toUniverseModel trPred _ hex hExBody x env cEnv]
      refine ⟨baseObj M.toUniverseModel (univCarrier M (origCnf iv)), ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hExBody hUnivW hAllW x
        (choraPushEnv (baseObj M.toUniverseModel (univCarrier M (origCnf iv))) env) cEnv]
      constructor
      · have huniv0 : ChoraEvalWith M.toUniverseModel trPred
            (origUnivAtIF.{1} (liftTerm 1 i) (var 0))
            (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) x
            (choraPushEnv (baseObj M.toUniverseModel (univCarrier M (origCnf iv))) env)
            Fin.elim0 :=
          (origUnivAtIF_eval_nat M hDom.coherent trPred (liftTerm 1 i) (var 0) hi1 hvar0
            (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) x _ Fin.elim0 iv
            (by rw [eval_lift1 M.toUniverseModel i hi1 _ x env hi]; exact hiv)).2
            (choraEvalTerm_var_zero M.toUniverseModel _ x env hvar0)
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (origUnivAtIF.{1} (liftTerm 1 i) (var 0))
          (origUnivAtIF_wellScoped (d := d + 1) hi1 hvar0) hUnivW x _ cEnv).2 huniv0
      · refine (origDefAllEF_eval_gen_export M.toUniverseModel trPred hcd
          (liftTerm 1 i) (var 0) (liftTerm 1 c) (liftTerm 1 m)
          hi1 hvar0 hc1 hm1 hAllW x _
          cEnv iv P (M.natEmbed mv)
          (by rw [eval_lift1 M.toUniverseModel i hi1 _ x env hi]; exact hiv)
          (by rw [eval_lift1 M.toUniverseModel c hc1 _ x env hc]; exact hcv)
          (by rw [eval_lift1 M.toUniverseModel m hm1 _ x env hm]; exact hmv)).2 ?_
        intro E hE av hmem
        have huE : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
            (choraPushEnv (baseObj M.toUniverseModel (univCarrier M (origCnf iv))) env) =
            baseObj M.toUniverseModel (univCarrier M (origCnf iv)) :=
          choraEvalTerm_var_zero M.toUniverseModel _ x env hvar0
        rcases hE with ⟨uv, huv, hsem⟩
        rw [huE] at huv
        have huv' : uv = univCarrier M (origCnf iv) :=
          baseObj_injective M.toUniverseModel huv.symm
        subst huv'
        rw [huE] at hmem
        have hmemU : hDom.val av ∈ origU h (origLevel iv) := by
          apply (mem_univCarrier_iff M hDom iv av).1
          exact hmem
        rcases isTotalFuncEnvInUSem_iff M.toUniverseModel E (univCarrier M (origCnf iv)) |>.1 hsem with ⟨_, _, e, hEe, hmemu⟩
        have henvU : ∀ k, hDom.val (e k) ∈ origU h (origLevel iv) := by
          intro k; have hk := hmemu k; rw [mem_univCarrier_iff M hDom iv (e k)] at hk; exact hk
        have hSem := (origFormAtUpdatedSem_iff_evalFull_export M hDom hcd cEnv hS iv P E e av
          hEe (fun j => (mem_univCarrier_iff M hDom iv (e j)).2 (henvU j))
          ((mem_univCarrier_iff M hDom iv av).2 hmemU))
        have hiff : OrigEvalFull h (origLevel iv) P
            (Function.update (fun k => hDom.val (e k)) 0 (hDom.val av)) ↔
            av = M.natEmbed mv := by
          rcases hD.1 (fun k => hDom.val (e k)) henvU with ⟨a0, ha0, huniq⟩
          have hSecond := hD.2 (fun k => hDom.val (e k)) henvU
          constructor
          · intro hEv
            have h1 := huniq (hDom.val av) ⟨hmemU, hEv⟩
            have h2 := huniq (vnNat.{0} mv) ⟨hmemVn, hSecond⟩
            apply hDom.val_injective
            rw [hDom.val_natEmbed]
            exact h1.trans h2.symm
          · intro h
            rw [h, hDom.val_natEmbed]
            exact hSecond
        exact hSem.trans hiff
private theorem origCandAtSF_eval_gen (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n m : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true) (hm : WellScopedChoraTerm d m = true)
    (hw : WellScopedChora d cd (origCandAtSF.{1} n m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (nv mv : ℕ)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nv))
    (hmv : ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed mv)) :
    ChoraEvalWith M.toUniverseModel trPred (origCandAtSF.{1} n m) hw x env cEnv ↔
      ∃ (i : ℕ) (P : OrigFormula), i < nv ∧ origMetaCode P < nv ∧ OrigDefIn h i P mv := by
  unfold origCandAtSF at hw ⊢
  have hnW := wf_andF_left hw
  have hr1 := wf_andF_right hw
  have hmW := wf_andF_left hr1
  have hex := wf_andF_right hr1
  have hr2 := wf_existsF_body hex
  have hr3 := wf_existsF_body hr2
  have hiW := wf_andF_left hr3
  have hrest := wf_andF_right hr3
  have hltIW := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hltCW := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hcsW := wf_andF_left hrest3
  have hrest4 := wf_andF_right hrest3
  have hgW := wf_andF_left hrest4
  have hdefW := wf_andF_right hrest4
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hn2 : WellScopedChoraTerm (d + 2) (liftTerm 2 n) = true :=
    wellScoped_liftTerm 2 hn
  have hm2 : WellScopedChoraTerm (d + 2) (liftTerm 2 m) = true :=
    wellScoped_liftTerm 2 hm
  have hg0W : WellScopedChora (d + 2) 0 (origSyntaxGuardZeroF.{1} 2 (var 0)) = true :=
    origSyntaxGuardZeroF_wellScoped hvar0
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hw hnW hr1 x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hmW hex x env cEnv]
  constructor
  · rintro ⟨hnE, hmE, hexE⟩
    have hnV := (stdNatF_eval_cd_export M.toUniverseModel trPred n hnW hn x env cEnv).1 hnE
    rcases hnV with ⟨nv0, hnv0⟩
    have hnv0' : nv0 = nv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hnv0.symm.trans hnv))
    subst nv0
    have hmV := (stdNatF_eval_cd_export M.toUniverseModel trPred m hmW hm x env cEnv).1 hmE
    rcases hmV with ⟨mv0, hmv0⟩
    have hmv0' : mv0 = mv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hmv0.symm.trans hmv))
    subst mv0
    rw [existsF_eval_canon M.toUniverseModel trPred _ hex hr2 x env cEnv] at hexE
    rcases hexE with ⟨i0, hiE⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hr2 hr3 x
      (choraPushEnv i0 env) cEnv] at hiE
    rcases hiE with ⟨c0, hcE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hiW hrest x
      (choraPushEnv c0 (choraPushEnv i0 env)) cEnv] at hcE
    rcases hcE with ⟨hiE, hrestE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hltIW hrest2 x _ cEnv] at hrestE
    rcases hrestE with ⟨hltIE, hrestE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hltCW hrest3 x _ cEnv] at hrestE
    rcases hrestE with ⟨hltCE, hrestE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest3 hcsW hrest4 x _ cEnv] at hrestE
    rcases hrestE with ⟨hcsE, hrestE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest4 hgW hdefW x _ cEnv] at hrestE
    rcases hrestE with ⟨hgE, hdefE⟩
    rcases (stdNatF_eval_cd_export M.toUniverseModel trPred (var 1) hiW hvar1 x _ cEnv).1 hiE with
      ⟨iv0, hiv0E⟩
    have hvar1E : ChoraEvalTerm M.toUniverseModel (var 1) hvar1 x
        (choraPushEnv c0 (choraPushEnv i0 env)) = i0 := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel c0 x (choraPushEnv i0 env) hvar1]
      exact choraEvalTerm_var_zero M.toUniverseModel i0 x env _
    have hi0eq : i0 = baseObj M.toUniverseModel (M.natEmbed iv0) := by
      rw [← hvar1E]
      exact hiv0E
    have hltI : iv0 < nv := by
      have hh := (memF_eval_canon_export M.toUniverseModel trPred (var 1) (liftTerm 2 n) hvar1 hn2
        hltIW x _ cEnv).1 hltIE
      rw [hvar1E, eval_lift2 M.toUniverseModel n hn2 c0 i0 x env hn, hi0eq, hnv] at hh
      exact (natEmbed_mem_iff M.toUniverseModel iv0 nv).1
        (by simpa [higherMem, baseObj] using hh)
    rcases (stdNatF_eval_cd_export M.toUniverseModel trPred (var 0) hcsW hvar0 x _ cEnv).1 hcsE with
      ⟨cv, hcvE⟩
    have hc0eval : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv c0 (choraPushEnv i0 env)) = c0 :=
      choraEvalTerm_var_zero M.toUniverseModel c0 x (choraPushEnv i0 env) hvar0
    have hc0v : c0 = baseObj M.toUniverseModel (M.natEmbed cv) := by
      rw [← hc0eval]
      exact hcvE
    have hg0E : ChoraEvalWith M.toUniverseModel trPred
        (origSyntaxGuardZeroF.{1} 2 (var 0)) hg0W x
        (choraPushEnv c0 (choraPushEnv i0 env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (origSyntaxGuardZeroF.{1} 2 (var 0)) hg0W hgW x _ cEnv).1 hgE
    have hce0 : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv c0 (choraPushEnv i0 env)) = baseObj M.toUniverseModel (M.natEmbed cv) := by
      rw [hc0eval]
      exact hc0v
    have hgV := (origSyntaxGuardZeroF_eval_nat M.toUniverseModel trPred 2 (var 0) hvar0
      hg0W x _ Fin.elim0 cv hce0).1 hg0E
    have hc0ex : ∃ P : OrigFormula,
        c0 = baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)) := by
      rcases hgV with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨h22, P, hP⟩
      · omega
      · omega
      · exact ⟨P, by rw [hc0v, hP]⟩
    rcases hc0ex with ⟨P, hc0eq⟩
    have hltC : origMetaCode P < nv := by
      have hh := (memF_eval_canon_export M.toUniverseModel trPred (var 0) (liftTerm 2 n) hvar0 hn2
        hltCW x _ cEnv).1 hltCE
      rw [choraEvalTerm_var_zero M.toUniverseModel c0 x _ hvar0,
        eval_lift2 M.toUniverseModel n hn2 c0 i0 x env hn, hnv, hc0eq] at hh
      exact (natEmbed_mem_iff M.toUniverseModel (origMetaCode P) nv).1
        (by simpa [higherMem, baseObj] using hh)
    have hdefR := (origDefAtSF_eval_nat M hDom trPred hcd
      (var 1) (var 0) (liftTerm 2 m) hvar1 hvar0 hm2 hdefW x _
      cEnv S_minus hS iv0 P mv hiv0E
      (by rw [hc0eval]; exact hc0eq)
      (by rw [eval_lift2 M.toUniverseModel m hm2 c0 i0 x env hm]; exact hmv)).1 hdefE
    exact ⟨iv0, P, hltI, hltC, hdefR⟩
  · rintro ⟨iv0, P, hltI, hltP, hDef⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred n hnW hn x env cEnv).2 ⟨nv, hnv⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred m hmW hm x env cEnv).2 ⟨mv, hmv⟩
    · rw [existsF_eval_canon M.toUniverseModel trPred _ hex hr2 x env cEnv]
      refine ⟨baseObj M.toUniverseModel (M.natEmbed iv0), ?_⟩
      rw [existsF_eval_canon M.toUniverseModel trPred _ hr2 hr3 x _ cEnv]
      refine ⟨baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)), ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hiW hrest x _ cEnv]
      constructor
      · refine (stdNatF_eval_cd_export M.toUniverseModel trPred (var 1) hiW hvar1 x _ cEnv).2 ⟨iv0, ?_⟩
        rw [choraEvalTerm_var_succ_auto M.toUniverseModel
          (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))) x
          (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env) hvar1]
        exact choraEvalTerm_var_zero M.toUniverseModel _ x env _
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hltIW hrest2 x _ cEnv]
      constructor
      · refine (memF_eval_canon_export M.toUniverseModel trPred (var 1) (liftTerm 2 n) hvar1 hn2
          hltIW x _ cEnv).2 ?_
        rw [choraEvalTerm_var_succ_auto M.toUniverseModel
          (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))) x
          (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env) hvar1,
          choraEvalTerm_var_zero M.toUniverseModel _ x env _,
          eval_lift2 M.toUniverseModel n hn2 _ _ x env hn, hnv]
        exact (natEmbed_mem_iff M.toUniverseModel iv0 nv).2 hltI
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hltCW hrest3 x _ cEnv]
      constructor
      · refine (memF_eval_canon_export M.toUniverseModel trPred (var 0) (liftTerm 2 n) hvar0 hn2
          hltCW x _ cEnv).2 ?_
        rw [choraEvalTerm_var_zero M.toUniverseModel _ x _ hvar0,
          eval_lift2 M.toUniverseModel n hn2 _ _ x env hn, hnv]
        exact (natEmbed_mem_iff M.toUniverseModel (origMetaCode P) nv).2 hltP
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest3 hcsW hrest4 x _ cEnv]
      constructor
      · refine (stdNatF_eval_cd_export M.toUniverseModel trPred (var 0) hcsW hvar0 x _ cEnv).2
          ⟨origMetaCode P, ?_⟩
        exact choraEvalTerm_var_zero M.toUniverseModel _ x _ hvar0
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest4 hgW hdefW x _ cEnv]
      constructor
      · have hg0E : ChoraEvalWith M.toUniverseModel trPred
            (origSyntaxGuardZeroF.{1} 2 (var 0)) hg0W x
            (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)))
              (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env)) Fin.elim0 :=
          (origSyntaxGuardZeroF_eval_nat M.toUniverseModel trPred 2 (var 0) hvar0 hg0W x _
            Fin.elim0 (origMetaCode P)
            (choraEvalTerm_var_zero M.toUniverseModel _ x _ hvar0)).2
            (Or.inr (Or.inr ⟨rfl, P, rfl⟩))
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (origSyntaxGuardZeroF.{1} 2 (var 0)) hg0W hgW x _ cEnv).2 hg0E
      · have hivE : ChoraEvalTerm M.toUniverseModel (var 1) hvar1 x
            (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)))
              (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env)) =
            baseObj M.toUniverseModel (M.natEmbed iv0) := by
          rw [choraEvalTerm_var_succ_auto M.toUniverseModel
            (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))) x
            (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env) hvar1]
          exact choraEvalTerm_var_zero M.toUniverseModel _ x env _
        have hcvE2 : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
            (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)))
              (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env)) =
            baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)) :=
          choraEvalTerm_var_zero M.toUniverseModel _ x _ hvar0
        have hmvE2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 m) hm2 x
            (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed (origMetaCode P)))
              (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iv0)) env)) =
            baseObj M.toUniverseModel (M.natEmbed mv) := by
          rw [eval_lift2 M.toUniverseModel m hm2 _ _ x env hm]
          exact hmv
        exact (origDefAtSF_eval_nat M hDom trPred hcd (var 1) (var 0) (liftTerm 2 m)
          hvar1 hvar0 hm2 hdefW x _ cEnv S_minus hS iv0 P mv hivE hcvE2 hmvE2).2 hDef
theorem origCandAtSF_eval_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n m : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true) (hm : WellScopedChoraTerm d m = true)
    (hw : WellScopedChora d cd (origCandAtSF.{1} n m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (nv mv : ℕ)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nv))
    (hmv : ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed mv)) :
    ChoraEvalWith M.toUniverseModel trPred (origCandAtSF.{1} n m) hw x env cEnv ↔
      mv ∈ OrigCandidates h nv := by
  have hgen := origCandAtSF_eval_gen M hDom trPred hcd n m hn hm hw x env cEnv S_minus hS nv mv hnv hmv
  constructor
  · intro H
    rcases hgen.1 H with ⟨i, P, hi, hP, hDef⟩
    exact ⟨i, hi, P, hP, hDef⟩
  · rintro ⟨i, hi, P, hP, hDef⟩
    exact hgen.2 ⟨i, P, hi, hP, hDef⟩
private theorem origCandMemBodyF_eval_gen (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n A k : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true) (hA : WellScopedChoraTerm d A = true)
    (hk : WellScopedChoraTerm d k = true)
    (hw : WellScopedChora d cd (origCandMemBodyF.{1} n A k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (nv kv : ℕ) (avA : HigherObj M.Carrier)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nv))
    (hkv : ChoraEvalTerm M.toUniverseModel k hk x env =
      baseObj M.toUniverseModel (M.natEmbed kv))
    (hAe : ChoraEvalTerm M.toUniverseModel A hA x env = avA) :
    ChoraEvalWith M.toUniverseModel trPred (origCandMemBodyF.{1} n A k) hw x env cEnv ↔
      (higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed kv)) avA ↔
        kv ∈ OrigCandidates h nv) := by
  unfold origCandMemBodyF at hw ⊢
  have hiW := wf_impF_left hw
  have hiffW := wf_impF_right hw
  have hmemW := wf_iffF_left hiffW
  have hcandW := wf_iffF_right hiffW
  rw [impF_eval_canon M.toUniverseModel trPred _ _ hw hiW hiffW x env cEnv]
  constructor
  · intro H
    have hstd := (stdNatF_eval_cd_export M.toUniverseModel trPred k hiW hk x env cEnv).2 ⟨kv, hkv⟩
    have hiff := H hstd
    rw [iffF_eval_canon M.toUniverseModel trPred _ _ hiffW hmemW hcandW x env cEnv] at hiff
    rw [memF_eval_canon_export M.toUniverseModel trPred k A hk hA hmemW x env cEnv] at hiff
    rw [origCandAtSF_eval_nat M hDom trPred hcd n k hn hk hcandW x env cEnv S_minus hS
      nv kv hnv hkv] at hiff
    rw [hkv, hAe] at hiff
    exact hiff
  · intro H hstd
    rcases (stdNatF_eval_cd_export M.toUniverseModel trPred k hiW hk x env cEnv).1 hstd with
      ⟨kv', hkv'⟩
    have hkv'' : kv' = kv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hkv'.symm.trans hkv))
    subst kv'
    rw [iffF_eval_canon M.toUniverseModel trPred _ _ hiffW hmemW hcandW x env cEnv]
    rw [memF_eval_canon_export M.toUniverseModel trPred k A hk hA hmemW x env cEnv]
    rw [origCandAtSF_eval_nat M hDom trPred hcd n k hn hk hcandW x env cEnv S_minus hS
      nv kv hnv hkv]
    rw [hkv, hAe]
    exact H
private theorem origCandSetMatchF_eval_gen (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n A : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true) (hA : WellScopedChoraTerm d A = true)
    (hw : WellScopedChora d cd (origCandSetMatchF.{1} n A) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (nv : ℕ) (avA : HigherObj M.Carrier)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nv))
    (hAe : ChoraEvalTerm M.toUniverseModel A hA x env = avA) :
    ChoraEvalWith M.toUniverseModel trPred (origCandSetMatchF.{1} n A) hw x env cEnv ↔
      ∀ kv : ℕ,
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed kv)) avA ↔
          kv ∈ OrigCandidates h nv := by
  unfold origCandSetMatchF at hw ⊢
  have hFor := wf_forallF_body hw
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hn1 : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hA1 : WellScopedChoraTerm (d + 1) (liftTerm 1 A) = true :=
    wellScoped_liftTerm 1 hA
  rw [forallF_eval_canon M.toUniverseModel trPred _ hw hFor x env cEnv]
  constructor
  · intro H kv
    exact (origCandMemBodyF_eval_gen M hDom trPred hcd
      (liftTerm 1 n) (liftTerm 1 A) (var 0) hn1 hA1 hvar0 hFor x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed kv)) env) cEnv S_minus hS nv kv avA
      (by rw [eval_lift1 M.toUniverseModel n hn1 _ x env hn]; exact hnv)
      (choraEvalTerm_var_zero M.toUniverseModel _ x env hvar0)
      (by rw [eval_lift1 M.toUniverseModel A hA1 _ x env hA]; exact hAe)).1
      (H (baseObj M.toUniverseModel (M.natEmbed kv)))
  · intro H y
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x (choraPushEnv y env) = y :=
      choraEvalTerm_var_zero M.toUniverseModel y x env hvar0
    by_cases hy : ∃ kv : ℕ, y = baseObj M.toUniverseModel (M.natEmbed kv)
    · rcases hy with ⟨kv, rfl⟩
      rw [origCandMemBodyF_eval_gen M hDom trPred hcd
        (liftTerm 1 n) (liftTerm 1 A) (var 0) hn1 hA1 hvar0 hFor x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed kv)) env) cEnv S_minus hS nv kv avA
        (by rw [eval_lift1 M.toUniverseModel n hn1 _ x env hn]; exact hnv)
        (choraEvalTerm_var_zero M.toUniverseModel _ x env hvar0)
        (by rw [eval_lift1 M.toUniverseModel A hA1 _ x env hA]; exact hAe)]
      exact H kv
    · unfold origCandMemBodyF
      have hiW := wf_impF_left hFor
      have hiffW := wf_impF_right hFor
      rw [impF_eval_canon M.toUniverseModel trPred _ _ hFor hiW hiffW x _ cEnv]
      intro hstd
      rcases (stdNatF_eval_cd_export M.toUniverseModel trPred (var 0) hiW hvar0 x _ cEnv).1 hstd
        with ⟨kv, hkv⟩
      exact absurd ⟨kv, by rw [← hvar0e]; exact hkv⟩ hy
private theorem origCandSetMatch_eq_mem (M : UniverseModel.{u}) {n : ℕ}
    (A : HigherObj M.Carrier) (hA : ∀ kv : ℕ,
      higherMem M (baseObj M (M.natEmbed kv)) A ↔ kv ∈ OrigCandidates h n)
    (kv : ℕ) :
    higherMem M (baseObj M (M.natEmbed kv)) A ↔
      kv ∈ (finite_origCandidates h n).toFinset := by
  rw [hA kv]
  exact (Set.Finite.mem_toFinset (finite_origCandidates h n)).symm
theorem origStepAtSF_eval_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n s : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true) (hs : WellScopedChoraTerm d s = true)
    (hw : WellScopedChora d cd (origStepAtSF.{1} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (nv sv : ℕ)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nv))
    (hsv : ChoraEvalTerm M.toUniverseModel s hs x env =
      baseObj M.toUniverseModel (M.natEmbed sv)) :
    ChoraEvalWith M.toUniverseModel trPred (origStepAtSF.{1} n s) hw x env cEnv ↔
      sv = OrigStepSum h nv := by
  unfold origStepAtSF at hw ⊢
  have hnW := wf_andF_left hw
  have hr1 := wf_andF_right hw
  have hsW := wf_andF_left hr1
  have hex := wf_andF_right hr1
  have hExBody := wf_existsF_body hex
  have hsetW := wf_andF_left hExBody
  have hsumW := wf_andF_right hExBody
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hn1 : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hs1 : WellScopedChoraTerm (d + 1) (liftTerm 1 s) = true :=
    wellScoped_liftTerm 1 hs
  have hsum0 : WellScopedChora (d + 1) 0 (finiteSumF (var 0) (liftTerm 1 s)) = true :=
    finiteSumF_wellScoped hvar0 hs1
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hw hnW hr1 x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hsW hex x env cEnv]
  constructor
  · rintro ⟨hnE, hsE, hexE⟩
    rcases (stdNatF_eval_cd_export M.toUniverseModel trPred n hnW hn x env cEnv).1 hnE with
      ⟨nv0, hnv0⟩
    have hnv0' : nv0 = nv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hnv0.symm.trans hnv))
    subst nv0
    rcases (stdNatF_eval_cd_export M.toUniverseModel trPred s hsW hs x env cEnv).1 hsE with
      ⟨sv0, hsv0⟩
    have hsv0' : sv0 = sv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hsv0.symm.trans hsv))
    subst sv0
    rw [existsF_eval_canon M.toUniverseModel trPred _ hex hExBody x env cEnv] at hexE
    rcases hexE with ⟨avA, hAE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hExBody hsetW hsumW x
      (choraPushEnv avA env) cEnv] at hAE
    rcases hAE with ⟨hsetE, hsumE⟩
    have hsetSem := (origCandSetMatchF_eval_gen M hDom trPred hcd
      (liftTerm 1 n) (var 0) hn1 hvar0 hsetW x (choraPushEnv avA env) cEnv S_minus hS nv avA
      (by rw [eval_lift1 M.toUniverseModel n hn1 avA x env hn]; exact hnv)
      (choraEvalTerm_var_zero M.toUniverseModel avA x env hvar0)).1 hsetE
    have hsumE0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (finiteSumF (var 0) (liftTerm 1 s)) hsum0 hsumW x (choraPushEnv avA env) cEnv).1 hsumE
    have hsumR := (finiteSumF_eval_finset M.toUniverseModel trPred (var 0) (liftTerm 1 s)
      hvar0 hs1 hsum0 x (choraPushEnv avA env) Fin.elim0
      (finite_origCandidates h nv).toFinset
      (origCandSetMatch_eq_mem M.toUniverseModel avA hsetSem)).1 hsumE0
    rw [eval_lift1 M.toUniverseModel s hs1 avA x env hs, hsv] at hsumR
    have hsumEq : sv = (finite_origCandidates h nv).toFinset.sum id :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel hsumR)
    simpa [OrigStepSum] using hsumEq
  · intro hEq
    have hEq' : sv = (finite_origCandidates h nv).toFinset.sum id := by
      simpa [OrigStepSum] using hEq
    let A : HigherObj M.Carrier :=
      ⟨1, ⟨0, fun x : M.Carrier => ∃ k : ℕ, x = M.natEmbed k ∧ k ∈ OrigCandidates h nv⟩⟩
    have hAmem : ∀ kv : ℕ,
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed kv)) A ↔
          kv ∈ OrigCandidates h nv := by
      intro kv
      change (∃ k : ℕ, M.natEmbed kv = M.natEmbed k ∧ k ∈ OrigCandidates h nv) ↔ _
      constructor
      · rintro ⟨k, hk, hmem⟩
        have hkvk : kv = k := M.natEmbed_inj hk
        subst hkvk
        exact hmem
      · intro hmem
        exact ⟨kv, rfl, hmem⟩
    have hsetE := (origCandSetMatchF_eval_gen M hDom trPred hcd
      (liftTerm 1 n) (var 0) hn1 hvar0 hsetW x (choraPushEnv A env) cEnv S_minus hS nv A
      (by rw [eval_lift1 M.toUniverseModel n hn1 A x env hn]; exact hnv)
      (choraEvalTerm_var_zero M.toUniverseModel A x env hvar0)).2 hAmem
    have hsumTarget : ChoraEvalTerm M.toUniverseModel (liftTerm 1 s) hs1 x
        (choraPushEnv A env) = baseObj M.toUniverseModel
          (M.natEmbed ((finite_origCandidates h nv).toFinset.sum id)) := by
      rw [eval_lift1 M.toUniverseModel s hs1 A x env hs, hsv, hEq']
    have hsumE0 := (finiteSumF_eval_finset M.toUniverseModel trPred (var 0) (liftTerm 1 s)
      hvar0 hs1 hsum0 x (choraPushEnv A env) Fin.elim0
      (finite_origCandidates h nv).toFinset
      (origCandSetMatch_eq_mem M.toUniverseModel A hAmem)).2 hsumTarget
    have hsumE := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (finiteSumF (var 0) (liftTerm 1 s)) hsum0 hsumW x (choraPushEnv A env) cEnv).2 hsumE0
    refine ⟨?_, ?_, ?_⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred n hnW hn x env cEnv).2 ⟨nv, hnv⟩
    · exact (stdNatF_eval_cd_export M.toUniverseModel trPred s hsW hs x env cEnv).2 ⟨sv, hsv⟩
    · rw [existsF_eval_canon M.toUniverseModel trPred _ hex hExBody x env cEnv]
      refine ⟨A, ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hExBody hsetW hsumW x
        (choraPushEnv A env) cEnv]
      exact ⟨hsetE, hsumE⟩
