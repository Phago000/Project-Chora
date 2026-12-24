/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwdAux
/-!
# Forward evaluation of the universe and theta right-hand sides

At an arbitrary class environment, the right-hand sides of the universe-shift
and theta-shift clauses evaluate to the corresponding carrier-level semantic
existential.  These two helper lemmas are shared by the term extraction.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u
theorem univFnAt_origCnf_eq {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) (k : ℕ) (w : M.Carrier)
    (hmem : M.mem w (univCarrier M (origCnf k))) :
    M.univFnAt (origCnf k) w = origUnivM hDom k w := by
  apply hDom.val_injective
  have hmem' : hDom.val w ∈ origU h (origCnf k).val.toOrdinal := by
    rw [← hDom.univCarrier_val (origCnf k)]
    exact (hDom.val_mem_iff w (univCarrier M (origCnf k))).1 hmem
  rw [hDom.univFnAt_val (origCnf k) w hmem']
  rw [val_origUnivM]
  rfl

theorem termUnivRhs_eval_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ) (s : OrigTerm)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed sv))
    (hsv : sv = origTermCode s)
    (hRw : WellScopedChora 6 cd
      (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
        OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k s v C ∧
        D = baseObj M.toUniverseModel (origUnivM hDom k v) := by
  unfold origSatTermUnivRhsF at hRw ⊢
  have hbody := wf_existsF_body hRw
  have hbaseW := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hmemW := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hsatW := wf_andF_left hrest2
  have hunivW := wf_andF_right hrest2
  have hvar0_6 : WellScopedChoraTerm 6 (var 0) = true :=
    wellScoped_var (d := 6) (by omega)
  have hvar1_6 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar2_6 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar3_6 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have hvar4_6 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have hvar5_6 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have hv0_7 : WellScopedChoraTerm 7 (var 0) = true :=
    wellScoped_var (d := 7) (by omega)
  have hla : WellScopedChoraTerm 7 (liftTerm 1 (var 5)) = true :=
    wellScoped_liftTerm 1 hvar5_6
  have hlb : WellScopedChoraTerm 7 (liftTerm 1 (var 4)) = true :=
    wellScoped_liftTerm 1 hvar4_6
  have hlc : WellScopedChoraTerm 7 (liftTerm 1 (var 3)) = true :=
    wellScoped_liftTerm 1 hvar3_6
  have hld : WellScopedChoraTerm 7 (liftTerm 1 (var 2)) = true :=
    wellScoped_liftTerm 1 hvar2_6
  have hle : WellScopedChoraTerm 7 (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 hvar1_6
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [existsF_eval_canon M.toUniverseModel trPred _ hRw hbody x env6 cEnv]
  constructor
  · rintro ⟨y, hy⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv] at hy
    rcases hy with ⟨hbaseE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv] at hy
    rcases hy with ⟨hmemE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hunivW x env7 cEnv] at hy
    rcases hy with ⟨hsatE, hunivE⟩
    rcases (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hv0_7 x env7 cEnv).1
      hbaseE with ⟨w, hw⟩
    have hyw : y = baseObj M.toUniverseModel w :=
      (choraEvalTerm_var_zero M.toUniverseModel y x env6 hv0_7).symm.trans hw
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x env7 =
        baseObj M.toUniverseModel w := by
      change ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x (choraPushEnv y env6) = _
      rw [choraEvalTerm_var_zero]
      exact hyw
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 hvar4_6]
      rw [termVar4 M.toUniverseModel A B C D E F x hvar4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 hvar3_6]
      exact termVar3 M.toUniverseModel A B C D E F x hvar3_6
    have hmem := (formMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
      hv0_7 hlb hmemW x env7 cEnv).1 hmemE
    rw [hyeq, hbeq] at hmem
    have hmem' : M.mem w (univCarrier M (origCnf k)) :=
      (higherMem_base M.toUniverseModel w (univCarrier M (origCnf k))).1 hmem
    have hsem : OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k s w C :=
      (termSatAt_lift1_vars_iff_sem trPred cIdx hcd x cEnv A B C D E F y k sv s w
        hA hE hsv hyw hsatW).1 hsatE
    have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
      rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 hvar2_6]
      exact termVar2 M.toUniverseModel A B C D E F x hvar2_6
    have huw : WellScopedChora 7 0
        (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) = true :=
      univAtF_wellScoped hlb hv0_7 hld
    have huniv0 : ChoraEvalWith M.toUniverseModel trPred
        (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) huw x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred _ huw hunivW x env7 cEnv).1 hunivE
    have huniv := (univAtF_eval_in M hDom.coherent trPred
      (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2)) hlb hv0_7 hld huw
      x env7 Fin.elim0 (origCnf k) w hbeq hyeq hmem').1 huniv0
    have hDw : D = baseObj M.toUniverseModel (origUnivM hDom k w) := by
      rw [← hdeq, huniv, univFnAt_origCnf_eq hDom k w hmem']
    exact ⟨w, hmem', hsem, hDw⟩
  · rintro ⟨vv, hmemV, hsem, hDv⟩
    let y : HigherObj M.Carrier := baseObj M.toUniverseModel vv
    refine ⟨y, ?_⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hunivW x env7 cEnv]
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x env7 =
        baseObj M.toUniverseModel vv := by
      change ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x (choraPushEnv y env6) = _
      rw [choraEvalTerm_var_zero]
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 hvar4_6]
      rw [termVar4 M.toUniverseModel A B C D E F x hvar4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 hvar3_6]
      exact termVar3 M.toUniverseModel A B C D E F x hvar3_6
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hv0_7 x env7 cEnv).2
        ⟨vv, hyeq⟩
    · refine (formMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
        hv0_7 hlb hmemW x env7 cEnv).2 ?_
      rw [hyeq, hbeq]
      exact (higherMem_base M.toUniverseModel vv (univCarrier M (origCnf k))).2 hmemV
    · exact (termSatAt_lift1_vars_iff_sem trPred cIdx hcd x cEnv A B C D E F y k sv s vv
        hA hE hsv hyeq hsatW).2 hsem
    · have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
        rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 hvar2_6]
        exact termVar2 M.toUniverseModel A B C D E F x hvar2_6
      have huw : WellScopedChora 7 0
          (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) = true :=
        univAtF_wellScoped hlb hv0_7 hld
      refine (choraEvalWith_cd_drop M.toUniverseModel trPred _ huw hunivW x env7 cEnv).2 ?_
      refine (univAtF_eval_in M hDom.coherent trPred
        (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2)) hlb hv0_7 hld huw
        x env7 Fin.elim0 (origCnf k) vv hbeq hyeq hmemV).2 ?_
      rw [hdeq, hDv, univFnAt_origCnf_eq hDom k vv hmemV]


theorem termThetaRhs_eval_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < 2)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ) (s : OrigTerm) (val : M.Carrier)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed sv))
    (hsv : sv = origTermCode s)
    (hD : D = baseObj M.toUniverseModel val)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (hRw : WellScopedChora 6 2
      (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
        OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k s v C ∧
        D = baseObj M.toUniverseModel (origThetaM hDom k v) := by
  unfold origSatTermThetaRhsF at hRw ⊢
  have hbody := wf_existsF_body hRw
  have hbaseW := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hmemW := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hsatW := wf_andF_left hrest2
  have hthetaW := wf_andF_right hrest2
  have hv0_7 : WellScopedChoraTerm 7 (var 0) = true :=
    wellScoped_var (d := 7) (by omega)
  have hvar1_6 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar2_6 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar3_6 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have hvar4_6 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have hvar5_6 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have hla : WellScopedChoraTerm 7 (liftTerm 1 (var 5)) = true :=
    wellScoped_liftTerm 1 hvar5_6
  have hlb : WellScopedChoraTerm 7 (liftTerm 1 (var 4)) = true :=
    wellScoped_liftTerm 1 hvar4_6
  have hlc : WellScopedChoraTerm 7 (liftTerm 1 (var 3)) = true :=
    wellScoped_liftTerm 1 hvar3_6
  have hld : WellScopedChoraTerm 7 (liftTerm 1 (var 2)) = true :=
    wellScoped_liftTerm 1 hvar2_6
  have hle : WellScopedChoraTerm 7 (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 hvar1_6
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [existsF_eval_canon M.toUniverseModel trPred _ hRw hbody x env6 cEnv]
  constructor
  · rintro ⟨y, hy⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv] at hy
    rcases hy with ⟨hbaseE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv] at hy
    rcases hy with ⟨hmemE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hthetaW x env7 cEnv] at hy
    rcases hy with ⟨hsatE, hthetaE⟩
    rcases (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hv0_7 x env7 cEnv).1
      hbaseE with ⟨w, hw⟩
    have hyw : y = baseObj M.toUniverseModel w :=
      (choraEvalTerm_var_zero M.toUniverseModel y x env6 hv0_7).symm.trans hw
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x env7 =
        baseObj M.toUniverseModel w := by
      change ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x (choraPushEnv y env6) = _
      rw [choraEvalTerm_var_zero]
      exact hyw
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 hvar4_6]
      rw [termVar4 M.toUniverseModel A B C D E F x hvar4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 hvar3_6]
      exact termVar3 M.toUniverseModel A B C D E F x hvar3_6
    have hmem := (formMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
      hv0_7 hlb hmemW x env7 cEnv).1 hmemE
    rw [hyeq, hbeq] at hmem
    have hmem' : M.mem w (univCarrier M (origCnf k)) :=
      (higherMem_base M.toUniverseModel w (univCarrier M (origCnf k))).1 hmem
    have hsem : OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k s w C :=
      (termSatAt_lift1_vars_iff_sem trPred cIdx hcd x cEnv A B C D E F y k sv s w
        hA hE hsv hyw hsatW).1 hsatE
    have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
      rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 hvar2_6]
      exact termVar2 M.toUniverseModel A B C D E F x hvar2_6
    have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 5)) hla x env7 =
        baseObj M.toUniverseModel (M.natEmbed k) := by
      rw [eval_lift1 M.toUniverseModel (var 5) hla y x env6 hvar5_6]
      rw [termVar5 M.toUniverseModel A B C D E F x hvar5_6, hA]
    have hwvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 =
        baseObj M.toUniverseModel val := by
      rw [hdeq, hD]
    have hthetaV := (origHenkinAtF_eval_gen hDom trPred
      (liftTerm 1 (var 5)) (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))
      hla hlb hv0_7 hld hthetaW x env7 cEnv hSm k w val hkvE hbeq hyeq hwvE).1 hthetaE
    exact ⟨w, hmem', hsem, by rw [hD, hthetaV]⟩
  · rintro ⟨vv, hmemV, hsem, hDv⟩
    let y : HigherObj M.Carrier := baseObj M.toUniverseModel vv
    refine ⟨y, ?_⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hthetaW x env7 cEnv]
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x env7 =
        baseObj M.toUniverseModel vv := by
      change ChoraEvalTerm M.toUniverseModel (var 0) hv0_7 x (choraPushEnv y env6) = _
      rw [choraEvalTerm_var_zero]
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 hvar4_6]
      rw [termVar4 M.toUniverseModel A B C D E F x hvar4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 hvar3_6]
      exact termVar3 M.toUniverseModel A B C D E F x hvar3_6
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hv0_7 x env7 cEnv).2
        ⟨vv, hyeq⟩
    · refine (formMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
        hv0_7 hlb hmemW x env7 cEnv).2 ?_
      rw [hyeq, hbeq]
      exact (higherMem_base M.toUniverseModel vv (univCarrier M (origCnf k))).2 hmemV
    · exact (termSatAt_lift1_vars_iff_sem trPred cIdx hcd x cEnv A B C D E F y k sv s vv
        hA hE hsv hyeq hsatW).2 hsem
    · have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
        rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 hvar2_6]
        exact termVar2 M.toUniverseModel A B C D E F x hvar2_6
      have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 5)) hla x env7 =
          baseObj M.toUniverseModel (M.natEmbed k) := by
        rw [eval_lift1 M.toUniverseModel (var 5) hla y x env6 hvar5_6]
        rw [termVar5 M.toUniverseModel A B C D E F x hvar5_6, hA]
      have hwvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 =
          baseObj M.toUniverseModel val := by
        rw [hdeq, hD]
      refine (origHenkinAtF_eval_gen hDom trPred
        (liftTerm 1 (var 5)) (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))
        hla hlb hv0_7 hld hthetaW x env7 cEnv hSm k vv val hkvE hbeq hyeq hwvE).2 ?_
      have hDv' := hDv
      rw [hD] at hDv'
      exact baseObj_injective M.toUniverseModel hDv'

