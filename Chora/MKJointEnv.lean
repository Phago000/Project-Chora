/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraCDLift
public import Chora.ChoraAstCode

/-!
# The parity-keyed joint MK environment

MK objects (carried on the even keys `2k`) and MK classes (carried on the odd
keys `2j+1`) live in a single frozen `Layer (1, 2)` environment object.  The
module reuses `Block2Record.rec5F` and `KuratowskiEnv.envLookupF` unchanged,
and supplies the exact object-language closure and push operations.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-! ## Semantic joint environments -/

/-- The parity-keyed joint environment predicate. -/
def jointEnvPred (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    Order1 M.Carrier 3 :=
  fun P =>
    (∃ i : Fin d, P = kPair (M.natEmbed (2 * i.val)) (env i)) ∨
    (∃ j : Fin cd, ∃ z : M.Carrier, cEnv j z ∧
      P = kPair (M.natEmbed (2 * j.val + 1)) z)

/-- The canonical joint environment object. -/
def jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    HigherObj M.Carrier :=
  ⟨1, ⟨2, jointEnvPred M env cEnv⟩⟩

/-- Object lookup: the even key `2i`. -/
def ObjLookupSem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier) (i : ℕ)
    (y : M.Carrier) : Prop :=
  EnvLookupSem M EC (2 * i) y

/-- Class lookup: the odd key `2j+1`. -/
def ClsLookupSem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier) (j : ℕ)
    (z : M.Carrier) : Prop :=
  EnvLookupSem M EC (2 * j + 1) z

/-- The class environment extracted from a joint environment without any choice. -/
def clsEnvOf (M : UniverseModel.{u}) (EC : HigherObj M.Carrier) (cd : ℕ) :
    Fin cd → (M.Carrier → Prop) :=
  fun j z => ClsLookupSem M EC j.val z

/-- Exact agreement of a joint environment with a finite object environment. -/
def JointObjMatchesExact (M : UniverseModel.{u}) {d : ℕ}
    (EC : HigherObj M.Carrier) (env : Fin d → M.Carrier) : Prop :=
  ∀ (k : ℕ) (z : M.Carrier), ObjLookupSem M EC k z ↔ ∃ h : k < d, z = env ⟨k, h⟩

/-- Exact agreement of a joint environment with a finite class environment. -/
def JointClsMatchesExact (M : UniverseModel.{u}) {cd : ℕ}
    (EC : HigherObj M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) : Prop :=
  ∀ (j : Fin cd) (z : M.Carrier), ClsLookupSem M EC j.val z ↔ cEnv j z

theorem jointEnvObj_block1 (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    (jointEnvObj M env cEnv).1 = 1 := rfl

theorem jointClsMatchesExact_clsEnvOf (M : UniverseModel.{u})
    (EC : HigherObj M.Carrier) (cd : ℕ) :
    JointClsMatchesExact M EC (clsEnvOf M EC cd) := by
  intro j z
  rfl

theorem exists_baseObj_eq_of_block0 {M : UniverseModel.{u}} {y : HigherObj M.Carrier}
    (hy : y.1 = 0) : ∃ c : M.Carrier, y = baseObj M c := by
  rcases y with ⟨m, x⟩
  cases m with
  | zero => exact ⟨x, rfl⟩
  | succ m => simp at hy

private theorem mem_jointEnvObj_iff (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop))
    (p : HigherObj M.Carrier) :
    higherMem M p (jointEnvObj M env cEnv) ↔
      ∃ P : Order1 M.Carrier 2, p = ⟨1, ⟨1, P⟩⟩ ∧ jointEnvPred M env cEnv P := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero => simp [jointEnvObj, higherMem]
  | succ mp =>
      cases mp with
      | zero =>
          rcases p2 with ⟨kp, x⟩
          cases kp with
          | zero => simp [jointEnvObj, higherMem]
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [jointEnvObj, higherMem]
                  constructor
                  · intro h
                    exact ⟨x, rfl, h⟩
                  · rintro ⟨P, hp, hP⟩
                    cases hp
                    exact hP
              | succ kp => simp [jointEnvObj, higherMem]
      | succ mp => simp [jointEnvObj, higherMem]

private theorem mem_jointEnvObj_kPair_iff (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop))
    (p : HigherObj M.Carrier) :
    higherMem M p (jointEnvObj M env cEnv) ↔
      (∃ i : Fin d, p = kPairObj M (M.natEmbed (2 * i.val)) (env i)) ∨
      (∃ j : Fin cd, ∃ z : M.Carrier, cEnv j z ∧
        p = kPairObj M (M.natEmbed (2 * j.val + 1)) z) := by
  rw [mem_jointEnvObj_iff]
  constructor
  · rintro ⟨P, rfl, hP⟩
    rcases hP with ⟨i, rfl⟩ | ⟨j, z, hz, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, z, hz, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, z, hz, rfl⟩)
    · exact ⟨kPair (M.natEmbed (2 * i.val)) (env i), rfl, Or.inl ⟨i, rfl⟩⟩
    · exact ⟨kPair (M.natEmbed (2 * j.val + 1)) z, rfl, Or.inr ⟨j, z, hz, rfl⟩⟩

theorem jointObjMatchesExact_jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    JointObjMatchesExact M (jointEnvObj M env cEnv) env := by
  intro k z
  constructor
  · intro hlook
    unfold ObjLookupSem EnvLookupSem at hlook
    rcases hlook with ⟨p, hp, hsem⟩
    rcases (mem_jointEnvObj_kPair_iff M env cEnv p).1 hp with ⟨i, rfl⟩ | ⟨j, w, _, rfl⟩
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * i.val)) (env i))
      have hk : 2 * k = 2 * i.val := M.natEmbed_inj huniq.1
      have hki : k = i.val := by omega
      refine ⟨by omega, ?_⟩
      have hfin : i = ⟨k, by omega⟩ := Fin.ext hki.symm
      rw [← hfin]
      exact huniq.2
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * j.val + 1)) w)
      have hk : 2 * k = 2 * j.val + 1 := M.natEmbed_inj huniq.1
      omega
  · rintro ⟨hlt, rfl⟩
    unfold ObjLookupSem EnvLookupSem
    refine ⟨kPairObj M (M.natEmbed (2 * k)) (env ⟨k, hlt⟩),
      (mem_jointEnvObj_kPair_iff M env cEnv _).2 (Or.inl ⟨⟨k, hlt⟩, rfl⟩),
      isKPairSem_kPairObj M (M.natEmbed (2 * k)) (env ⟨k, hlt⟩)⟩

theorem jointClsMatchesExact_jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    JointClsMatchesExact M (jointEnvObj M env cEnv) cEnv := by
  intro j z
  unfold ClsLookupSem EnvLookupSem
  constructor
  · intro hlook
    rcases hlook with ⟨p, hp, hsem⟩
    rcases (mem_jointEnvObj_kPair_iff M env cEnv p).1 hp with ⟨i, rfl⟩ | ⟨j', w, hw, rfl⟩
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * i.val)) (env i))
      have hk : 2 * j.val + 1 = 2 * i.val := M.natEmbed_inj huniq.1
      omega
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * j'.val + 1)) w)
      have hk : 2 * j.val + 1 = 2 * j'.val + 1 := M.natEmbed_inj huniq.1
      have hj : j = j' := Fin.ext (by omega)
      subst hj
      rw [huniq.2]
      exact hw
  · intro hz
    refine ⟨kPairObj M (M.natEmbed (2 * j.val + 1)) z,
      (mem_jointEnvObj_kPair_iff M env cEnv _).2 (Or.inr ⟨j, z, hz, rfl⟩),
      isKPairSem_kPairObj M (M.natEmbed (2 * j.val + 1)) z⟩

private theorem not_higherMem_baseObj_kPairObj (M : UniverseModel.{u})
    (a b z : M.Carrier) : ¬ higherMem M (baseObj M z) (kPairObj M a b) := by
  simp [baseObj, kPairObj, higherMem]

theorem isLayer12Like_jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) :
    IsLayer12Like M (jointEnvObj M env cEnv) := by
  intro s hs z
  rcases (mem_jointEnvObj_kPair_iff M env cEnv s).1 hs with ⟨i, rfl⟩ | ⟨j, w, _, rfl⟩
  · exact not_higherMem_baseObj_kPairObj M _ _ z
  · exact not_higherMem_baseObj_kPairObj M _ _ z

/-! ## Object-language lookups on joint environments -/

/-- Object lookup at the even key `2i`. -/
def objLookupF (EC i y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (baseF y)
    (existsF (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
      (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)))))

/-- Class lookup at the odd key `2j+1`. -/
def clsLookupF (EC j z : ChoraTerm) : ChoraFormula :=
  andF (stdNatF j) (andF (baseF z)
    (existsF (existsF
      (andF (addF (liftTerm 2 j) (liftTerm 2 j) (var 1))
        (andF (succF (var 1) (var 0))
          (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z)))))))

theorem objLookupF_wellScoped {dep : ℕ} {EC i y : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hi : WellScopedChoraTerm dep i = true)
    (hy : WellScopedChoraTerm dep y = true) :
    WellScopedChora dep 0 (objLookupF EC i y) = true := by
  unfold objLookupF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact baseF_wellScoped hy
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := dep + 1) (by omega))
  · exact envLookupF_wellScoped (wellScoped_liftTerm 1 hEC)
      (wellScoped_var (d := dep + 1) (by omega)) (wellScoped_liftTerm 1 hy)

theorem objLookupF_noTr (EC i y : ChoraTerm) :
    noTr (objLookupF EC i y) = true := by
  simp [objLookupF, andF, existsF, noTr, stdNatF_noTr, baseF_noTr, addF_noTr,
    envLookupF_noTr]

theorem objLookupF_len_le (EC i y : ChoraTerm) :
    (objLookupF EC i y).len ≤
      1000000 * ((encodeChoraTerm EC).length + (encodeChoraTerm i).length +
        (encodeChoraTerm y).length) + 100000000 := by
  have hsi := stdNatF_len_le i
  have hby := baseF_len_le y
  have ha := addF_len_le (liftTerm 1 i) (liftTerm 1 i) (var 0)
  have he := envLookupF_len_le (liftTerm 1 EC) (var 0) (liftTerm 1 y)
  have hli := liftTerm_len_le 1 i
  have hlE := liftTerm_len_le 1 EC
  have hly := liftTerm_len_le 1 y
  have hv := var_len 0
  simp only [objLookupF, andF_len, existsF_len]
  omega

theorem clsLookupF_wellScoped {dep : ℕ} {EC j z : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hj : WellScopedChoraTerm dep j = true)
    (hz : WellScopedChoraTerm dep z = true) :
    WellScopedChora dep 0 (clsLookupF EC j z) = true := by
  unfold clsLookupF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hj
  apply andF_wellScoped
  · exact baseF_wellScoped hz
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_liftTerm 2 hj) (wellScoped_liftTerm 2 hj)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega))
  · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
      (wellScoped_var (d := dep + 2) (by omega)) (wellScoped_liftTerm 2 hz)

theorem clsLookupF_noTr (EC j z : ChoraTerm) :
    noTr (clsLookupF EC j z) = true := by
  simp [clsLookupF, andF, existsF, noTr, stdNatF_noTr, baseF_noTr, addF_noTr,
    succF_noTr, envLookupF_noTr]

theorem clsLookupF_len_le (EC j z : ChoraTerm) :
    (clsLookupF EC j z).len ≤
      1000000 * ((encodeChoraTerm EC).length + (encodeChoraTerm j).length +
        (encodeChoraTerm z).length) + 100000000 := by
  have hsj := stdNatF_len_le j
  have hbz := baseF_len_le z
  have ha := addF_len_le (liftTerm 2 j) (liftTerm 2 j) (var 1)
  have hs := succF_len_le (var 1) (var 0)
  have he := envLookupF_len_le (liftTerm 2 EC) (var 0) (liftTerm 2 z)
  have hlj := liftTerm_len_le 2 j
  have hlE := liftTerm_len_le 2 EC
  have hlz := liftTerm_len_le 2 z
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [clsLookupF, andF_len, existsF_len]
  omega

theorem objLookupF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC i y : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true)
    (hi : WellScopedChoraTerm dep i = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 0 (objLookupF EC i y) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (objLookupF EC i y) h x env cEnv ↔
      ∃ iv : ℕ, ∃ yv : M.Carrier,
        ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M y hy x env = baseObj M yv ∧
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) iv yv := by
  have h' : WellScopedChora dep 0
      (andF (stdNatF i) (andF (baseF y)
        (existsF (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
          (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)))))) = true := by
    simpa only [objLookupF] using h
  rw [choraEvalWith_proof_irrel M trPred (objLookupF EC i y) h h' x env cEnv]
  delta objLookupF
  simp only [andF_eval M trPred, existsF_eval M trPred,
    stdNatF_eval M trPred i _ hi x env cEnv,
    baseF_eval M trPred y _ hy x env cEnv,
    addF_eval M trPred,
    envLookupF_eval M trPred (liftTerm 1 EC) (var 0) (liftTerm 1 y)
      (wellScoped_liftTerm 1 hEC) (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hy),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep i _ hi,
    choraEvalTerm_proof_irrel M dep y _ hy,
    choraEvalTerm_proof_irrel M dep EC _ hEC]
  constructor
  · rintro ⟨⟨iv, hiv⟩, hyb0, kObj, hkEval⟩
    rcases exists_baseObj_of_zero hyb0 with ⟨yb, hyb⟩
    have hbody : WellScopedChora (dep + 1) 0
        (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
          (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y))) = true :=
      wf_existsF_body (wf_andF_right (wf_andF_right h'))
    have hkEvalC : ChoraEvalWith M trPred
        (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
          (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y))) hbody x
        (choraPushEnv kObj env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hbody x (choraPushEnv kObj env) cEnv).1 hkEval
    rw [andF_eval M trPred] at hkEvalC
    have hAddP : WellScopedChora (dep + 1) 0
        (addF (liftTerm 1 i) (liftTerm 1 i) (var 0)) = true :=
      wf_andF_left hbody
    have hEnvP : WellScopedChora (dep + 1) 0
        (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)) = true :=
      wf_andF_right hbody
    have hadd : ChoraEvalWith M trPred
        (addF (liftTerm 1 i) (liftTerm 1 i) (var 0)) hAddP x
        (choraPushEnv kObj env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hAddP x (choraPushEnv kObj env) cEnv).1
        hkEvalC.1
    have henv : ChoraEvalWith M trPred
        (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)) hEnvP x
        (choraPushEnv kObj env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hEnvP x (choraPushEnv kObj env) cEnv).1
        hkEvalC.2
    rw [addF_eval M trPred (liftTerm 1 i) (liftTerm 1 i) (var 0)
      (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := dep + 1) (by omega)) hAddP x
      (choraPushEnv kObj env) cEnv] at hadd
    rw [envLookupF_eval M trPred (liftTerm 1 EC) (var 0) (liftTerm 1 y)
      (wellScoped_liftTerm 1 hEC) (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hy) hEnvP x (choraPushEnv kObj env) cEnv] at henv
    simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep i _ hi,
      choraEvalTerm_proof_irrel M dep y _ hy,
      choraEvalTerm_proof_irrel M dep EC _ hEC] at hadd henv
    rcases hadd with ⟨m, n, p, hm, hn, hp, haddSum⟩
    rcases henv with ⟨kv, yv, hkv, hyv, hsem⟩
    have him : iv = m := M.natEmbed_inj (baseObj_injective M (hiv.symm.trans hm))
    have hin : iv = n := M.natEmbed_inj (baseObj_injective M (hiv.symm.trans hn))
    have hpk : p = kv := M.natEmbed_inj (baseObj_injective M (hp.symm.trans hkv))
    have hkvEq : kv = 2 * iv := by omega
    have hybv : yb = yv := baseObj_injective M (hyb.symm.trans hyv)
    refine ⟨iv, yv, hiv, by rw [← hybv]; exact hyb, ?_⟩
    change EnvLookupSem M (ChoraEvalTerm M EC hEC x env) (2 * iv) yv
    rw [← hkvEq]
    exact hsem
  · rintro ⟨iv, yv, hiv, hyv, hsem⟩
    refine ⟨⟨iv, hiv⟩, ?_, baseObj M (M.natEmbed (iv + iv)), ?_⟩
    · rw [hyv]; rfl
    · have hbody : WellScopedChora (dep + 1) 0
          (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
            (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y))) = true :=
        wf_existsF_body (wf_andF_right (wf_andF_right h'))
      refine (choraEvalWith_proof_irrel M trPred
        (andF (addF (liftTerm 1 i) (liftTerm 1 i) (var 0))
          (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y))) _ hbody x
        (choraPushEnv (baseObj M (M.natEmbed (iv + iv))) env) cEnv).2 ?_
      rw [andF_eval M trPred]
      constructor
      · have hAddP : WellScopedChora (dep + 1) 0
            (addF (liftTerm 1 i) (liftTerm 1 i) (var 0)) = true :=
          wf_andF_left hbody
        refine (choraEvalWith_proof_irrel M trPred
          (addF (liftTerm 1 i) (liftTerm 1 i) (var 0)) _ hAddP x
          (choraPushEnv (baseObj M (M.natEmbed (iv + iv))) env) cEnv).2 ?_
        rw [addF_eval M trPred (liftTerm 1 i) (liftTerm 1 i) (var 0)
          (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hi)
          (wellScoped_var (d := dep + 1) (by omega)) hAddP x
          (choraPushEnv (baseObj M (M.natEmbed (iv + iv))) env) cEnv]
        refine ⟨iv, iv, iv + iv, ?_, ?_, ?_, rfl⟩
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep i _ hi]
          exact hiv
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep i _ hi]
          exact hiv
        · simp only [choraEvalTerm_var_zero]
      · have hEnvP : WellScopedChora (dep + 1) 0
            (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)) = true :=
          wf_andF_right hbody
        refine (choraEvalWith_proof_irrel M trPred
          (envLookupF (liftTerm 1 EC) (var 0) (liftTerm 1 y)) _ hEnvP x
          (choraPushEnv (baseObj M (M.natEmbed (iv + iv))) env) cEnv).2 ?_
        rw [envLookupF_eval M trPred (liftTerm 1 EC) (var 0) (liftTerm 1 y)
          (wellScoped_liftTerm 1 hEC) (wellScoped_var (d := dep + 1) (by omega))
          (wellScoped_liftTerm 1 hy) hEnvP x
          (choraPushEnv (baseObj M (M.natEmbed (iv + iv))) env) cEnv]
        simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep y _ hy,
          choraEvalTerm_proof_irrel M dep EC _ hEC]
        refine ⟨iv + iv, yv, rfl, ?_, ?_⟩
        · simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep y _ hy] using hyv
        · rw [show iv + iv = 2 * iv by omega]
          exact hsem

theorem clsLookupF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC j z : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true)
    (hj : WellScopedChoraTerm dep j = true)
    (hz : WellScopedChoraTerm dep z = true)
    (h : WellScopedChora dep 0 (clsLookupF EC j z) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (clsLookupF EC j z) h x env cEnv ↔
      ∃ jv : ℕ, ∃ zv : M.Carrier,
        ChoraEvalTerm M j hj x env = baseObj M (M.natEmbed jv) ∧
        ChoraEvalTerm M z hz x env = baseObj M zv ∧
        ClsLookupSem M (ChoraEvalTerm M EC hEC x env) jv zv := by
  let body : ChoraFormula :=
    andF (addF (liftTerm 2 j) (liftTerm 2 j) (var 1))
      (andF (succF (var 1) (var 0))
        (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z)))
  have h' : WellScopedChora dep 0
      (andF (stdNatF j) (andF (baseF z) (existsF (existsF body)))) = true := by
    simpa only [clsLookupF, body] using h
  rw [choraEvalWith_proof_irrel M trPred (clsLookupF EC j z) h h' x env cEnv]
  delta clsLookupF
  simp only [andF_eval M trPred, existsF_eval M trPred,
    stdNatF_eval M trPred j _ hj x env cEnv,
    baseF_eval M trPred z _ hz x env cEnv,
    choraEvalTerm_proof_irrel M dep j _ hj,
    choraEvalTerm_proof_irrel M dep z _ hz]
  have hex1 : WellScopedChora (dep + 1) 0 (existsF body) = true :=
    wf_existsF_body (wf_andF_right (wf_andF_right h'))
  have hbody : WellScopedChora (dep + 2) 0 body = true :=
    wf_existsF_body hex1
  have hAddP : WellScopedChora (dep + 2) 0
      (addF (liftTerm 2 j) (liftTerm 2 j) (var 1)) = true := wf_andF_left hbody
  have hSuccEnvP : WellScopedChora (dep + 2) 0
      (andF (succF (var 1) (var 0))
        (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z))) = true :=
    wf_andF_right hbody
  have hSuccP : WellScopedChora (dep + 2) 0 (succF (var 1) (var 0)) = true :=
    wf_andF_left hSuccEnvP
  have hEnvP : WellScopedChora (dep + 2) 0
      (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z)) = true :=
    wf_andF_right hSuccEnvP
  have hvar1 : WellScopedChoraTerm (dep + 2) (var 1) = true :=
    wellScoped_var (d := dep + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (dep + 2) (var 0) = true :=
    wellScoped_var (d := dep + 2) (by omega)
  constructor
  · rintro ⟨⟨jv, hjv⟩, hzb0, kObj, hkEval⟩
    rcases exists_baseObj_of_zero hzb0 with ⟨zb, hzb⟩
    have hkEvalC : ChoraEvalWith M trPred (existsF body) hex1 x
        (choraPushEnv kObj env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hex1 x
        (choraPushEnv kObj env) cEnv).1 hkEval
    rw [existsF_eval M trPred] at hkEvalC
    rcases hkEvalC with ⟨k'Obj, hk'Eval⟩
    have hk'C : ChoraEvalWith M trPred body hbody x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hbody x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv).1 hk'Eval
    rw [andF_eval M trPred] at hk'C
    have hadd : ChoraEvalWith M trPred
        (addF (liftTerm 2 j) (liftTerm 2 j) (var 1)) hAddP x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hAddP x _ cEnv).1 hk'C.1
    have hse : ChoraEvalWith M trPred
        (andF (succF (var 1) (var 0))
          (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z))) hSuccEnvP x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hSuccEnvP x _ cEnv).1 hk'C.2
    rw [andF_eval M trPred] at hse
    have hsucc : ChoraEvalWith M trPred (succF (var 1) (var 0)) hSuccP x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hSuccP x _ cEnv).1 hse.1
    have henv : ChoraEvalWith M trPred
        (envLookupF (liftTerm 2 EC) (var 0) (liftTerm 2 z)) hEnvP x
        (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hEnvP x _ cEnv).1 hse.2
    rw [addF_eval M trPred (liftTerm 2 j) (liftTerm 2 j) (var 1)
      (wellScoped_liftTerm 2 hj) (wellScoped_liftTerm 2 hj) hvar1 hAddP x _ cEnv]
      at hadd
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep j _ hj] at hadd
    rcases hadd with ⟨m, n, p, hm, hn, hp, haddSum⟩
    have hsucc' := (succF_eval_nat_left M trPred (var 1) (var 0) hSuccP hvar1 hvar0
      x (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv p hp).1 hsucc
    rw [envLookupF_eval M trPred (liftTerm 2 EC) (var 0) (liftTerm 2 z)
      (wellScoped_liftTerm 2 hEC) hvar0 (wellScoped_liftTerm 2 hz) hEnvP x
      (choraPushEnv k'Obj (choraPushEnv kObj env)) cEnv] at henv
    simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep z _ hz,
      choraEvalTerm_proof_irrel M dep EC _ hEC] at hsucc' henv
    rcases henv with ⟨kv, zv, hkv, hzv, hsem⟩
    have hjm : jv = m := M.natEmbed_inj (baseObj_injective M (hjv.symm.trans hm))
    have hjn : jv = n := M.natEmbed_inj (baseObj_injective M (hjv.symm.trans hn))
    have hk' : kv = p + 1 := M.natEmbed_inj (baseObj_injective M (hkv.symm.trans hsucc'))
    have hkvEq : kv = 2 * jv + 1 := by omega
    have hzbv : zb = zv := baseObj_injective M (hzb.symm.trans hzv)
    refine ⟨jv, zv, hjv, by rw [← hzbv]; exact hzb, ?_⟩
    change EnvLookupSem M (ChoraEvalTerm M EC hEC x env) (2 * jv + 1) zv
    rw [← hkvEq]
    exact hsem
  · rintro ⟨jv, zv, hjv, hzv, hsem⟩
    refine ⟨⟨jv, hjv⟩, ?_, baseObj M (M.natEmbed (jv + jv)), ?_⟩
    · rw [hzv]; rfl
    · refine (choraEvalWith_proof_irrel M trPred _ _ hex1 x _ cEnv).2 ?_
      rw [existsF_eval M trPred]
      refine ⟨baseObj M (M.natEmbed (jv + jv + 1)), ?_⟩
      refine (choraEvalWith_proof_irrel M trPred _ _ hbody x _ cEnv).2 ?_
      rw [andF_eval M trPred]
      constructor
      · refine (choraEvalWith_proof_irrel M trPred _ _ hAddP x _ cEnv).2 ?_
        rw [addF_eval M trPred (liftTerm 2 j) (liftTerm 2 j) (var 1)
          (wellScoped_liftTerm 2 hj) (wellScoped_liftTerm 2 hj) hvar1 hAddP x _ cEnv]
        refine ⟨jv, jv, jv + jv, ?_, ?_, ?_, rfl⟩
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep j _ hj]
          exact hjv
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep j _ hj]
          exact hjv
        · simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · constructor
        · refine (choraEvalWith_proof_irrel M trPred _ _ hSuccP x _ cEnv).2 ?_
          rw [succF_eval_nat_left M trPred (var 1) (var 0) hSuccP hvar1 hvar0 x _ cEnv
            (jv + jv)]
          · simp only [choraEvalTerm_var_zero]
          · simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · refine (choraEvalWith_proof_irrel M trPred _ _ hEnvP x _ cEnv).2 ?_
          rw [envLookupF_eval M trPred (liftTerm 2 EC) (var 0) (liftTerm 2 z)
            (wellScoped_liftTerm 2 hEC) hvar0 (wellScoped_liftTerm 2 hz) hEnvP x _ cEnv]
          simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
            choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep z _ hz,
            choraEvalTerm_proof_irrel M dep EC _ hEC]
          refine ⟨jv + jv + 1, zv, rfl, ?_, ?_⟩
          · exact hzv
          · rw [show jv + jv + 1 = 2 * jv + 1 by omega]
            exact hsem

/-! ## Exact finite object environments in a joint environment -/

def jointDepthTotalF (EC depth : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth)))
    (existsF (objLookupF (liftTerm 2 EC) (var 1) (var 0))))

def jointDepthBoundF (EC depth : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (objLookupF (liftTerm 2 EC) (var 1) (var 0))
    (natLtF (var 1) (liftTerm 2 depth))))

def jointDepthUniqueF (EC : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (andF (objLookupF (liftTerm 3 EC) (var 2) (var 1))
      (objLookupF (liftTerm 3 EC) (var 2) (var 0)))
    (.e (var 1) (var 0)))))

def isJointEnvOfDepthF (EC depth : ChoraTerm) : ChoraFormula :=
  andF (isBlock1F EC)
    (andF (isLayer12LikeF EC)
      (andF (stdNatF depth)
        (andF (jointDepthTotalF EC depth)
          (andF (jointDepthBoundF EC depth) (jointDepthUniqueF EC)))))

def IsJointEnvOfDepthSem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier)
    (d : ℕ) : Prop :=
  EC.1 = 1 ∧ IsLayer12Like M EC ∧
    (∀ i : ℕ, i < d → ∃ y : M.Carrier, ObjLookupSem M EC i y) ∧
    (∀ i : ℕ, ∀ y : M.Carrier, ObjLookupSem M EC i y → i < d) ∧
    (∀ i : ℕ, ∀ y₁ y₂ : M.Carrier,
      ObjLookupSem M EC i y₁ → ObjLookupSem M EC i y₂ → y₁ = y₂)

theorem jointDepthTotalF_wellScoped {dep : ℕ} {EC depth : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true) :
    WellScopedChora dep 0 (jointDepthTotalF EC depth) = true := by
  unfold jointDepthTotalF
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
    · exact natLtF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hd)
  · apply existsF_wellScoped
    exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega))

theorem jointDepthBoundF_wellScoped {dep : ℕ} {EC depth : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true) :
    WellScopedChora dep 0 (jointDepthBoundF EC depth) = true := by
  unfold jointDepthBoundF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega))
  · exact natLtF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hd)

theorem jointDepthUniqueF_wellScoped {dep : ℕ} {EC : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true) :
    WellScopedChora dep 0 (jointDepthUniqueF EC) = true := by
  unfold jointDepthUniqueF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      (wellScoped_var (d := dep + 3) (by omega))

theorem isJointEnvOfDepthF_wellScoped {dep : ℕ} {EC depth : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true) :
    WellScopedChora dep 0 (isJointEnvOfDepthF EC depth) = true := by
  unfold isJointEnvOfDepthF
  apply andF_wellScoped
  · exact isBlock1F_wellScoped hEC
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped hEC
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact jointDepthTotalF_wellScoped hEC hd
  apply andF_wellScoped
  · exact jointDepthBoundF_wellScoped hEC hd
  · exact jointDepthUniqueF_wellScoped hEC

theorem jointDepthTotalF_noTr (EC depth : ChoraTerm) :
    noTr (jointDepthTotalF EC depth) = true := by
  simp [jointDepthTotalF, forallF, existsF, impF, andF, noTr, stdNatF_noTr,
    natLtF_noTr, objLookupF_noTr]

theorem jointDepthBoundF_noTr (EC depth : ChoraTerm) :
    noTr (jointDepthBoundF EC depth) = true := by
  simp [jointDepthBoundF, forallF, existsF, impF, andF, noTr, natLtF_noTr,
    objLookupF_noTr]

theorem jointDepthUniqueF_noTr (EC : ChoraTerm) :
    noTr (jointDepthUniqueF EC) = true := by
  simp [jointDepthUniqueF, forallF, existsF, impF, andF, noTr, objLookupF_noTr]

theorem isJointEnvOfDepthF_noTr (EC depth : ChoraTerm) :
    noTr (isJointEnvOfDepthF EC depth) = true := by
  simp [isJointEnvOfDepthF, andF, noTr, isBlock1F_noTr, isLayer12LikeF_noTr,
    stdNatF_noTr, jointDepthTotalF_noTr, jointDepthBoundF_noTr,
    jointDepthUniqueF_noTr]

theorem jointDepthTotalF_len_le (EC depth : ChoraTerm) :
    (jointDepthTotalF EC depth).len ≤
      10000000 * ((encodeChoraTerm EC).length + (encodeChoraTerm depth).length) +
        1000000000 := by
  have hstd0 := stdNatF_len_le (var 0)
  have hlt := natLtF_len (var 0) (liftTerm 1 depth)
  have hl := liftTerm_len_le 1 depth
  have hobj := objLookupF_len_le (liftTerm 2 EC) (var 1) (var 0)
  have hE := liftTerm_len_le 2 EC
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [jointDepthTotalF, forallF_len, impF_len, andF_len, existsF_len]
  omega

theorem jointDepthBoundF_len_le (EC depth : ChoraTerm) :
    (jointDepthBoundF EC depth).len ≤
      10000000 * ((encodeChoraTerm EC).length + (encodeChoraTerm depth).length) +
        1000000000 := by
  have hobj := objLookupF_len_le (liftTerm 2 EC) (var 1) (var 0)
  have hE := liftTerm_len_le 2 EC
  have hlt := natLtF_len (var 1) (liftTerm 2 depth)
  have hd := liftTerm_len_le 2 depth
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [jointDepthBoundF, forallF_len, impF_len]
  omega

theorem jointDepthUniqueF_len_le (EC : ChoraTerm) :
    (jointDepthUniqueF EC).len ≤
      10000000 * (encodeChoraTerm EC).length + 1000000000 := by
  have hobj1 := objLookupF_len_le (liftTerm 3 EC) (var 2) (var 1)
  have hobj0 := objLookupF_len_le (liftTerm 3 EC) (var 2) (var 0)
  have hE := liftTerm_len_le 3 EC
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have heq := eqF_len (var 1) (var 0)
  simp only [jointDepthUniqueF, forallF_len, impF_len, andF_len]
  omega

theorem isJointEnvOfDepthF_len_le (EC depth : ChoraTerm) :
    (isJointEnvOfDepthF EC depth).len ≤
      100000000 * ((encodeChoraTerm EC).length + (encodeChoraTerm depth).length) +
        10000000000 := by
  have hb := isBlock1F_len_le EC
  have hl := isLayer12LikeF_len_le EC
  have hs := stdNatF_len_le depth
  have ht := jointDepthTotalF_len_le EC depth
  have hd := jointDepthBoundF_len_le EC depth
  have hu := jointDepthUniqueF_len_le EC
  simp only [isJointEnvOfDepthF, andF_len]
  omega

theorem jointDepthTotalF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC depth : ChoraTerm) (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true)
    (h : WellScopedChora dep 0 (jointDepthTotalF EC depth) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (dv : ℕ)
    (hdv : ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv)) :
    ChoraEvalWith M trPred (jointDepthTotalF EC depth) h x env cEnv ↔
      ∀ i : ℕ, i < dv → ∃ y : M.Carrier,
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) i y := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth)))
    (existsF (objLookupF (liftTerm 2 EC) (var 1) (var 0)))
  have hBody : WellScopedChora (dep + 1) 0 body = true := wf_forallF_body h
  have hAnt : WellScopedChora (dep + 1) 0
      (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth))) = true :=
    wf_impF_left hBody
  have hCons : WellScopedChora (dep + 1) 0
      (existsF (objLookupF (liftTerm 2 EC) (var 1) (var 0))) = true :=
    wf_impF_right hBody
  have hStd : WellScopedChora (dep + 1) 0 (stdNatF (var 0)) = true :=
    wf_andF_left hAnt
  have hLt : WellScopedChora (dep + 1) 0
      (natLtF (var 0) (liftTerm 1 depth)) = true := wf_andF_right hAnt
  have hExBody : WellScopedChora (dep + 2) 0
      (objLookupF (liftTerm 2 EC) (var 1) (var 0)) = true :=
    wf_existsF_body hCons
  have hEval : ∀ iObj : HigherObj M.Carrier,
      ChoraEvalWith M trPred body hBody x (choraPushEnv iObj env) cEnv ↔
        ((∃ i : ℕ, iObj = baseObj M (M.natEmbed i)) →
          higherMem M iObj (baseObj M (M.natEmbed dv)) →
          ∃ yObj : HigherObj M.Carrier,
            ∃ kv : ℕ, ∃ yv : M.Carrier,
              iObj = baseObj M (M.natEmbed kv) ∧
              yObj = baseObj M yv ∧
              ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kv yv) := by
    intro iObj
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      andF_eval_canon M trPred _ _ hAnt hStd hLt,
      existsF_eval_canon M trPred _ hCons hExBody,
      stdNatF_eval M trPred (var 0) hStd
        (wellScoped_var (d := dep + 1) (by omega)) x
        (choraPushEnv iObj env) cEnv,
      natLtF_eval_auto M trPred (var 0) (liftTerm 1 depth) hLt x
        (choraPushEnv iObj env) cEnv,
      objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
        (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega)) hExBody _ _ _,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep EC _ hEC, hdv]
    rw [and_imp]
  change ChoraEvalWith M trPred (forallF body) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred body h hBody x env cEnv]
  constructor
  · intro H i hi
    have hstd : ∃ k : ℕ, baseObj M (M.natEmbed i) = baseObj M (M.natEmbed k) := ⟨i, rfl⟩
    have hmem : higherMem M (baseObj M (M.natEmbed i)) (baseObj M (M.natEmbed dv)) := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hi
    rcases ((hEval (baseObj M (M.natEmbed i))).1 (H (baseObj M (M.natEmbed i)))
      hstd hmem) with ⟨yObj, kv, yv, hkv, hyv, hsem⟩
    have hkvi : kv = i := M.natEmbed_inj (baseObj_injective M hkv.symm)
    refine ⟨yv, ?_⟩
    simpa [hkvi] using hsem
  · intro H iObj
    rw [hEval iObj]
    rintro ⟨i, rfl⟩ hmem
    have hi : i < dv := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hmem
    rcases H i hi with ⟨y, hy⟩
    refine ⟨baseObj M y, i, y, rfl, rfl, hy⟩

theorem jointDepthBoundF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC depth : ChoraTerm) (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true)
    (h : WellScopedChora dep 0 (jointDepthBoundF EC depth) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (dv : ℕ)
    (hdv : ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv)) :
    ChoraEvalWith M trPred (jointDepthBoundF EC depth) h x env cEnv ↔
      ∀ i : ℕ, ∀ y : M.Carrier,
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) i y → i < dv := by
  let body : ChoraFormula := impF
    (objLookupF (liftTerm 2 EC) (var 1) (var 0))
    (natLtF (var 1) (liftTerm 2 depth))
  have hFor1 : WellScopedChora (dep + 1) 0 (forallF body) = true :=
    wf_forallF_body h
  have hBody : WellScopedChora (dep + 2) 0 body = true := wf_forallF_body hFor1
  have hAnt : WellScopedChora (dep + 2) 0
      (objLookupF (liftTerm 2 EC) (var 1) (var 0)) = true := wf_impF_left hBody
  have hCons : WellScopedChora (dep + 2) 0
      (natLtF (var 1) (liftTerm 2 depth)) = true := wf_impF_right hBody
  have hEval : ∀ (iObj yObj : HigherObj M.Carrier),
      ChoraEvalWith M trPred body hBody x
          (choraPushEnv yObj (choraPushEnv iObj env)) cEnv ↔
        ((∃ kv : ℕ, ∃ yv : M.Carrier,
            iObj = baseObj M (M.natEmbed kv) ∧
            yObj = baseObj M yv ∧
            ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kv yv) →
          higherMem M iObj (baseObj M (M.natEmbed dv))) := by
    intro iObj yObj
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      natLtF_eval_auto M trPred (var 1) (liftTerm 2 depth) hCons x
        (choraPushEnv yObj (choraPushEnv iObj env)) cEnv,
      objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
        (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega)) hAnt x
        (choraPushEnv yObj (choraPushEnv iObj env)) cEnv,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep EC _ hEC, hdv]
  change ChoraEvalWith M trPred (forallF (forallF body)) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred (forallF body) h hFor1]
  simp only [forallF_eval_canon M trPred body hFor1 hBody]
  constructor
  · intro H i y hsem
    have hex : ∃ kv : ℕ, ∃ yv : M.Carrier,
        baseObj M (M.natEmbed i) = baseObj M (M.natEmbed kv) ∧
        baseObj M y = baseObj M yv ∧
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kv yv :=
      ⟨i, y, rfl, rfl, hsem⟩
    have hmem := (hEval (baseObj M (M.natEmbed i)) (baseObj M y)).1
      (H (baseObj M (M.natEmbed i)) (baseObj M y)) hex
    simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hmem
  · intro H iObj yObj
    rw [hEval iObj yObj]
    rintro ⟨iv, yv, hkv, hyv, hsem⟩
    have hlt := H iv yv hsem
    rw [hkv]
    simpa [baseObj, higherMem_base, natEmbed_mem_iff M iv dv] using hlt

theorem jointDepthUniqueF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC : ChoraTerm) (hEC : WellScopedChoraTerm dep EC = true)
    (h : WellScopedChora dep 0 (jointDepthUniqueF EC) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointDepthUniqueF EC) h x env cEnv ↔
      ∀ (i : ℕ) (y₁ y₂ : M.Carrier),
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) i y₁ →
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) i y₂ → y₁ = y₂ := by
  let body : ChoraFormula := impF
    (andF (objLookupF (liftTerm 3 EC) (var 2) (var 1))
      (objLookupF (liftTerm 3 EC) (var 2) (var 0)))
    (.e (var 1) (var 0))
  have hFor1 : WellScopedChora (dep + 1) 0 (forallF (forallF body)) = true :=
    wf_forallF_body h
  have hFor2 : WellScopedChora (dep + 2) 0 (forallF body) = true :=
    wf_forallF_body hFor1
  have hBody : WellScopedChora (dep + 3) 0 body = true := wf_forallF_body hFor2
  have hAnt : WellScopedChora (dep + 3) 0
      (andF (objLookupF (liftTerm 3 EC) (var 2) (var 1))
        (objLookupF (liftTerm 3 EC) (var 2) (var 0))) = true := wf_impF_left hBody
  have hCons : WellScopedChora (dep + 3) 0 (.e (var 1) (var 0)) = true :=
    wf_impF_right hBody
  have hA1 : WellScopedChora (dep + 3) 0
      (objLookupF (liftTerm 3 EC) (var 2) (var 1)) = true := wf_andF_left hAnt
  have hA2 : WellScopedChora (dep + 3) 0
      (objLookupF (liftTerm 3 EC) (var 2) (var 0)) = true := wf_andF_right hAnt
  have hEval : ∀ (iObj y₁Obj y₂Obj : HigherObj M.Carrier),
      ChoraEvalWith M trPred body hBody x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) cEnv ↔
        (((∃ kv : ℕ, ∃ yv : M.Carrier,
            iObj = baseObj M (M.natEmbed kv) ∧
            y₁Obj = baseObj M yv ∧
            ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kv yv) ∧
          (∃ kw : ℕ, ∃ yw : M.Carrier,
            iObj = baseObj M (M.natEmbed kw) ∧
            y₂Obj = baseObj M yw ∧
            ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kw yw)) →
          y₁Obj = y₂Obj) := by
    intro iObj y₁Obj y₂Obj
    have hEqEval : ChoraEvalWith M trPred (.e (var 1) (var 0)) hCons x
        (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) cEnv ↔
        y₁Obj = y₂Obj := by
      change ChoraEvalTerm M (var 1) _ x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) =
        ChoraEvalTerm M (var 0) _ x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) ↔
        y₁Obj = y₂Obj
      simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      andF_eval_canon M trPred _ _ hAnt hA1 hA2,
      objLookupF_eval M trPred (liftTerm 3 EC) (var 2) (var 1)
        (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (k := 1) (by omega)) hA1 _ _ _,
      objLookupF_eval M trPred (liftTerm 3 EC) (var 2) (var 0)
        (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega)) hA2 _ _ _,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep EC _ hEC]
    rw [hEqEval]
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred (forallF (forallF body)) h hFor1]
  simp only [forallF_eval_canon M trPred (forallF body) hFor1 hFor2]
  simp only [forallF_eval_canon M trPred body hFor2 hBody]
  constructor
  · intro H i y₁ y₂ h₁ h₂
    let iObj := baseObj M (M.natEmbed i)
    let y₁Obj := baseObj M y₁
    let y₂Obj := baseObj M y₂
    have hx1 : ∃ kv : ℕ, ∃ yv : M.Carrier,
        iObj = baseObj M (M.natEmbed kv) ∧
        y₁Obj = baseObj M yv ∧
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kv yv :=
      ⟨i, y₁, rfl, rfl, h₁⟩
    have hx2 : ∃ kw : ℕ, ∃ yw : M.Carrier,
        iObj = baseObj M (M.natEmbed kw) ∧
        y₂Obj = baseObj M yw ∧
        ObjLookupSem M (ChoraEvalTerm M EC hEC x env) kw yw :=
      ⟨i, y₂, rfl, rfl, h₂⟩
    have heq := ((hEval iObj y₁Obj y₂Obj).1 (H iObj y₁Obj y₂Obj)) ⟨hx1, hx2⟩
    exact baseObj_injective M heq
  · intro H iObj y₁Obj y₂Obj
    rw [hEval iObj y₁Obj y₂Obj]
    rintro ⟨⟨kv, yv, hkv, hy1, hs1⟩, ⟨kw, yw, hkw, hy2, hs2⟩⟩
    have hkvkw : kv = kw := M.natEmbed_inj (baseObj_injective M (hkv.symm.trans hkw))
    subst hkvkw
    have heq := H kv yv yw hs1 hs2
    rw [hy1, hy2, heq]

theorem isJointEnvOfDepthF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC depth : ChoraTerm) (hEC : WellScopedChoraTerm dep EC = true)
    (hd : WellScopedChoraTerm dep depth = true)
    (h : WellScopedChora dep 0 (isJointEnvOfDepthF EC depth) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isJointEnvOfDepthF EC depth) h x env cEnv ↔
      ∃ dv : ℕ,
        ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv) ∧
          IsJointEnvOfDepthSem M (ChoraEvalTerm M EC hEC x env) dv := by
  have hBlock : WellScopedChora dep 0 (isBlock1F EC) = true := wf_andF_left h
  have hRest1 : WellScopedChora dep 0
      (andF (isLayer12LikeF EC)
        (andF (stdNatF depth)
          (andF (jointDepthTotalF EC depth)
            (andF (jointDepthBoundF EC depth) (jointDepthUniqueF EC))))) = true :=
    wf_andF_right h
  have hLayer : WellScopedChora dep 0 (isLayer12LikeF EC) = true :=
    wf_andF_left hRest1
  have hRest2 : WellScopedChora dep 0
      (andF (stdNatF depth)
        (andF (jointDepthTotalF EC depth)
          (andF (jointDepthBoundF EC depth) (jointDepthUniqueF EC)))) = true :=
    wf_andF_right hRest1
  have hStd : WellScopedChora dep 0 (stdNatF depth) = true := wf_andF_left hRest2
  have hRest3 : WellScopedChora dep 0
      (andF (jointDepthTotalF EC depth)
        (andF (jointDepthBoundF EC depth) (jointDepthUniqueF EC))) = true :=
    wf_andF_right hRest2
  have hTotal : WellScopedChora dep 0 (jointDepthTotalF EC depth) = true :=
    wf_andF_left hRest3
  have hRest4 : WellScopedChora dep 0
      (andF (jointDepthBoundF EC depth) (jointDepthUniqueF EC)) = true :=
    wf_andF_right hRest3
  have hBound : WellScopedChora dep 0 (jointDepthBoundF EC depth) = true :=
    wf_andF_left hRest4
  have hUnique : WellScopedChora dep 0 (jointDepthUniqueF EC) = true :=
    wf_andF_right hRest4
  unfold isJointEnvOfDepthF
  simp only [andF_eval_canon M trPred _ _ h hBlock hRest1,
    andF_eval_canon M trPred _ _ hRest1 hLayer hRest2,
    andF_eval_canon M trPred _ _ hRest2 hStd hRest3,
    andF_eval_canon M trPred _ _ hRest3 hTotal hRest4,
    andF_eval_canon M trPred _ _ hRest4 hBound hUnique,
    isBlock1F_eval M trPred EC hEC hBlock x env cEnv,
    isLayer12LikeF_eval M trPred EC hEC hLayer x env cEnv,
    stdNatF_eval M trPred depth hStd hd x env cEnv]
  constructor
  · rintro ⟨h1, hL, ⟨dv, hdv⟩, ht, hbd, hu⟩
    refine ⟨dv, hdv, h1, hL, ?_, ?_, ?_⟩
    · exact (jointDepthTotalF_eval M trPred EC depth hEC hd hTotal x env cEnv dv hdv).1 ht
    · exact (jointDepthBoundF_eval M trPred EC depth hEC hd hBound x env cEnv dv hdv).1 hbd
    · exact (jointDepthUniqueF_eval M trPred EC hEC hUnique x env cEnv).1 hu
  · rintro ⟨dv, hdv, h1, hL, htot, hbd, hu⟩
    refine ⟨h1, hL, ⟨dv, hdv⟩, ?_, ?_, ?_⟩
    · exact (jointDepthTotalF_eval M trPred EC depth hEC hd hTotal x env cEnv dv hdv).2 htot
    · exact (jointDepthBoundF_eval M trPred EC depth hEC hd hBound x env cEnv dv hdv).2 hbd
    · exact (jointDepthUniqueF_eval M trPred EC hEC hUnique x env cEnv).2 hu

private def JointObjMatchesPrefix (M : UniverseModel.{u}) {d : ℕ}
    (EC : HigherObj M.Carrier) (env : Fin d → M.Carrier) : Prop :=
  ∀ (k : ℕ) (z : M.Carrier) (hk : k < d),
    ObjLookupSem M EC k z ↔ z = env ⟨k, hk⟩

private theorem exists_jointObj_prefix (M : UniverseModel.{u})
    (EC : HigherObj M.Carrier) :
    ∀ d : ℕ,
      (∀ i : ℕ, i < d → ∃ y : M.Carrier, ObjLookupSem M EC i y) →
      (∀ i : ℕ, ∀ y₁ y₂ : M.Carrier,
        ObjLookupSem M EC i y₁ → ObjLookupSem M EC i y₂ → y₁ = y₂) →
      ∃ env : Fin d → M.Carrier, JointObjMatchesPrefix M EC env := by
  intro d
  induction d with
  | zero =>
      intro _ _
      refine ⟨Fin.elim0, ?_⟩
      intro k z hk
      omega
  | succ d ih =>
      intro htot huniq
      rcases ih (fun i hi => htot i (Nat.lt_succ_of_lt hi)) huniq with ⟨env, henv⟩
      rcases htot d (Nat.lt_succ_self d) with ⟨y₀, hy₀⟩
      refine ⟨Fin.snoc env y₀, ?_⟩
      intro k z hk
      by_cases hkd : k < d
      · have hval : (⟨k, hk⟩ : Fin (d + 1)) = Fin.castSucc ⟨k, hkd⟩ := rfl
        rw [hval, Fin.snoc_castSucc]
        exact henv k z hkd
      · have hkeq : k = d := by omega
        subst k
        have hval : (⟨d, hk⟩ : Fin (d + 1)) = Fin.last d := rfl
        rw [hval, Fin.snoc_last]
        constructor
        · intro hz
          exact huniq d z y₀ hz hy₀
        · intro hz
          simpa [hz] using hy₀

private theorem jointObjMatchesPrefix_exact (M : UniverseModel.{u}) {d : ℕ}
    {EC : HigherObj M.Carrier} {env : Fin d → M.Carrier}
    (hp : JointObjMatchesPrefix M EC env)
    (hbound : ∀ i : ℕ, ∀ y : M.Carrier, ObjLookupSem M EC i y → i < d) :
    JointObjMatchesExact M EC env := by
  intro k z
  constructor
  · intro hk
    have hklt := hbound k z hk
    exact ⟨hklt, (hp k z hklt).1 hk⟩
  · rintro ⟨hklt, hz⟩
    exact (hp k z hklt).2 hz

theorem isJointEnvOfDepthSem_iff (M : UniverseModel.{u})
    (EC : HigherObj M.Carrier) (d : ℕ) :
    IsJointEnvOfDepthSem M EC d ↔
      EC.1 = 1 ∧ IsLayer12Like M EC ∧
        ∃ env : Fin d → M.Carrier, JointObjMatchesExact M EC env := by
  constructor
  · rintro ⟨h1, hL, htot, hbound, huniq⟩
    rcases exists_jointObj_prefix M EC d htot huniq with ⟨env, hp⟩
    exact ⟨h1, hL, env, jointObjMatchesPrefix_exact M hp hbound⟩
  · rintro ⟨h1, hL, env, henv⟩
    refine ⟨h1, hL, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨env ⟨i, hi⟩, (henv i _).2 ⟨hi, rfl⟩⟩
    · intro i y hy
      exact ((henv i y).1 hy).1
    · intro i y₁ y₂ h₁ h₂
      rcases (henv i y₁).1 h₁ with ⟨_, hy₁⟩
      rcases (henv i y₂).1 h₂ with ⟨_, hy₂⟩
      exact hy₁.trans hy₂.symm

theorem jointObjMatchesExact_unique_depth (M : UniverseModel.{u}) {d₁ d₂ : ℕ}
    {EC : HigherObj M.Carrier} {env₁ : Fin d₁ → M.Carrier}
    {env₂ : Fin d₂ → M.Carrier}
    (h₁ : JointObjMatchesExact M EC env₁) (h₂ : JointObjMatchesExact M EC env₂) :
    d₁ = d₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlook : ObjLookupSem M EC d₁ (env₂ ⟨d₁, hlt⟩) :=
      (h₂ d₁ (env₂ ⟨d₁, hlt⟩)).2 ⟨hlt, rfl⟩
    rcases (h₁ d₁ (env₂ ⟨d₁, hlt⟩)).1 hlook with ⟨h, _⟩
    omega
  · have hlook : ObjLookupSem M EC d₂ (env₁ ⟨d₂, hgt⟩) :=
      (h₁ d₂ (env₁ ⟨d₂, hgt⟩)).2 ⟨hgt, rfl⟩
    rcases (h₂ d₂ (env₁ ⟨d₂, hgt⟩)).1 hlook with ⟨h, _⟩
    omega

theorem jointObjMatchesExact_unique_val (M : UniverseModel.{u}) {d₁ d₂ : ℕ}
    {EC : HigherObj M.Carrier} {env₁ : Fin d₁ → M.Carrier}
    {env₂ : Fin d₂ → M.Carrier}
    (h₁ : JointObjMatchesExact M EC env₁) (h₂ : JointObjMatchesExact M EC env₂) :
    ∀ (k : ℕ) (hk₁ : k < d₁) (hk₂ : k < d₂),
      env₁ ⟨k, hk₁⟩ = env₂ ⟨k, hk₂⟩ := by
  intro k hk₁ hk₂
  have hlook : ObjLookupSem M EC k (env₂ ⟨k, hk₂⟩) :=
    (h₂ k (env₂ ⟨k, hk₂⟩)).2 ⟨hk₂, rfl⟩
  rcases (h₁ k (env₂ ⟨k, hk₂⟩)).1 hlook with ⟨_, hz⟩
  exact hz.symm

theorem jointObjMatchesExact_unique_env (M : UniverseModel.{u}) {d : ℕ}
    {EC : HigherObj M.Carrier} {env₁ env₂ : Fin d → M.Carrier}
    (h₁ : JointObjMatchesExact M EC env₁) (h₂ : JointObjMatchesExact M EC env₂) :
    env₁ = env₂ := by
  funext i
  exact jointObjMatchesExact_unique_val M h₁ h₂ i i.isLt i.isLt

/-! ## Empty joint environments -/

def jointEnvEmptyF (EC : ChoraTerm) : ChoraFormula :=
  forallF (forallF (notF (objLookupF (liftTerm 2 EC) (var 1) (var 0))))

def JointEnvEmptySem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier) : Prop :=
  ∀ i y, ¬ ObjLookupSem M EC i y

theorem jointEnvEmptyF_wellScoped {dep : ℕ} {EC : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true) :
    WellScopedChora dep 0 (jointEnvEmptyF EC) = true := by
  unfold jointEnvEmptyF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply notF_wellScoped
  exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
    (wellScoped_var (d := dep + 2) (k := 1) (by omega))
    (wellScoped_var (d := dep + 2) (by omega))

theorem jointEnvEmptyF_noTr (EC : ChoraTerm) :
    noTr (jointEnvEmptyF EC) = true := by
  simp [jointEnvEmptyF, forallF, notF, noTr, objLookupF_noTr]

theorem jointEnvEmptyF_len_le (EC : ChoraTerm) :
    (jointEnvEmptyF EC).len ≤ 10000000 * (encodeChoraTerm EC).length + 1000000000 := by
  have h := objLookupF_len_le (liftTerm 2 EC) (var 1) (var 0)
  have hl := liftTerm_len_le 2 EC
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [jointEnvEmptyF, forallF_len, notF_len]
  omega

theorem jointEnvEmptyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC : ChoraTerm) (hEC : WellScopedChoraTerm dep EC = true)
    (h : WellScopedChora dep 0 (jointEnvEmptyF EC) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointEnvEmptyF EC) h x env cEnv ↔
      JointEnvEmptySem M (ChoraEvalTerm M EC hEC x env) := by
  have h' : WellScopedChora dep 0
      (forallF (forallF (notF (objLookupF (liftTerm 2 EC) (var 1) (var 0))))) = true := by
    simpa only [jointEnvEmptyF] using h
  rw [choraEvalWith_proof_irrel M trPred (jointEnvEmptyF EC) h h' x env cEnv]
  delta jointEnvEmptyF
  simp only [forallF, notF, ChoraEvalWith,
    objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC _ hEC]
  classical
  simp only [not_not]
  constructor
  · intro H k z hkz
    apply H
    refine ⟨baseObj M (M.natEmbed k), baseObj M z, ?_⟩
    have hlenv : WellScopedChora (dep + 2) 0
        (objLookupF (liftTerm 2 EC) (var 1) (var 0)) = true :=
      objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M z) (choraPushEnv (baseObj M (M.natEmbed k)) env)
    have hiE : ChoraEvalTerm M (var 1) (wellScoped_var (d := dep + 2) (k := 1) (by omega)) x env2 =
        baseObj M (M.natEmbed k) := by
      simp [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hyE : ChoraEvalTerm M (var 0) (wellScoped_var (d := dep + 2) (by omega)) x env2 =
        baseObj M z := by
      simp [env2, choraEvalTerm_var_zero]
    have hcan : ChoraEvalWith M trPred
        (objLookupF (liftTerm 2 EC) (var 1) (var 0)) hlenv x env2 cEnv :=
      (objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
        (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega)) hlenv x env2 cEnv).2
        ⟨k, z, hiE, hyE, by
          simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep EC _ hEC] using hkz⟩
    exact (choraEvalWith_proof_irrel M trPred
      (objLookupF (liftTerm 2 EC) (var 1) (var 0)) _ hlenv x env2 cEnv).2 hcan
  · intro H
    rintro ⟨iObj, yObj, hlookup⟩
    have hlenv : WellScopedChora (dep + 2) 0
        (objLookupF (liftTerm 2 EC) (var 1) (var 0)) = true :=
      objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv yObj (choraPushEnv iObj env)
    have hcan : ChoraEvalWith M trPred
        (objLookupF (liftTerm 2 EC) (var 1) (var 0)) hlenv x env2 cEnv :=
      (choraEvalWith_proof_irrel M trPred
        (objLookupF (liftTerm 2 EC) (var 1) (var 0)) _ hlenv x env2 cEnv).1 hlookup
    rcases (objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)) hlenv x env2 cEnv).1 hcan with
      ⟨k, yv, hik, hyv, hsem⟩
    have hsem' : ObjLookupSem M (ChoraEvalTerm M EC hEC x env) k yv := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep EC _ hEC] using hsem
    exact H k yv hsem'

theorem jointEnvEmptySem_iff_matches (M : UniverseModel.{u})
    (EC : HigherObj M.Carrier) :
    JointObjMatchesExact M EC Fin.elim0 ↔ JointEnvEmptySem M EC := by
  unfold JointObjMatchesExact JointEnvEmptySem
  constructor
  · intro H k z hlook
    rcases (H k z).1 hlook with ⟨hlt, _⟩
    omega
  · intro H k z
    constructor
    · intro hlook
      exact False.elim (H k z hlook)
    · rintro ⟨hlt, _⟩
      omega

/-! ## Pushing an object into a joint environment -/

def jointPushObjAtZeroF (EC' y : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
    (iffF (existsF (andF (zeroF (var 0))
      (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
      (.e (var 0) (liftTerm 1 y))))

def jointPushObjShiftF (EC EC' : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
    (iffF (objLookupF (liftTerm 3 EC') (var 1) (var 0))
      (objLookupF (liftTerm 3 EC) (var 2) (var 0))))))

def jointPushObjClsInvF (EC EC' : ChoraTerm) : ChoraFormula :=
  forallF (forallF (iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
    (clsLookupF (liftTerm 2 EC) (var 1) (var 0))))

def jointPushObjF (EC y EC' : ChoraTerm) : ChoraFormula :=
  andF (baseF y) (andF (jointPushObjAtZeroF EC' y)
    (andF (jointPushObjShiftF EC EC') (jointPushObjClsInvF EC EC')))

def JointPushObjSem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier) (y : M.Carrier)
    (EC' : HigherObj M.Carrier) : Prop :=
  (∀ z : M.Carrier, ObjLookupSem M EC' 0 z ↔ z = y) ∧
    (∀ (k : ℕ) (z : M.Carrier),
      ObjLookupSem M EC' (k + 1) z ↔ ObjLookupSem M EC k z) ∧
    (∀ (j : ℕ) (z : M.Carrier),
      ClsLookupSem M EC' j z ↔ ClsLookupSem M EC j z)

private theorem jointPushObjAtZeroF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC' y : ChoraTerm)
    (hEC' : WellScopedChoraTerm dep EC' = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 0 (jointPushObjAtZeroF EC' y) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushObjAtZeroF EC' y) h x env cEnv ↔
      ∀ z : M.Carrier, ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) 0 z ↔
        baseObj M z = ChoraEvalTerm M y hy x env := by
  have hws : WellScopedChora dep 0
      (forallF (impF (baseF (var 0))
        (iffF (existsF (andF (zeroF (var 0))
          (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
          (.e (var 0) (liftTerm 1 y))))) = true := by
    simpa only [jointPushObjAtZeroF] using h
  rw [choraEvalWith_proof_irrel M trPred (jointPushObjAtZeroF EC' y) h hws x env cEnv]
  delta jointPushObjAtZeroF
  have himp : WellScopedChora (dep + 1) 0
      (impF (baseF (var 0))
        (iffF (existsF (andF (zeroF (var 0))
          (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
          (.e (var 0) (liftTerm 1 y)))) = true := hws
  have hiff : WellScopedChora (dep + 1) 0
      (iffF (existsF (andF (zeroF (var 0))
        (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
        (.e (var 0) (liftTerm 1 y))) = true := by
    apply iffF_wellScoped
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
      · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
          (wellScoped_var (d := dep + 2) (by omega))
          (wellScoped_var (d := dep + 2) (k := 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hy)
  rw [forallF_eval M trPred]
  change (∀ y_1 : HigherObj M.Carrier, ChoraEvalWith M trPred
    (impF (baseF (var 0))
      (iffF (existsF (andF (zeroF (var 0))
        (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
        (.e (var 0) (liftTerm 1 y)))) himp x (choraPushEnv y_1 env) cEnv) ↔ _
  simp only [impF_eval M trPred,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 1) (by omega))]
  change (∀ y_1 : HigherObj M.Carrier, y_1.fst = 0 → ChoraEvalWith M trPred
    (iffF (existsF (andF (zeroF (var 0))
      (objLookupF (liftTerm 2 EC') (var 0) (var 1))))
      (.e (var 0) (liftTerm 1 y))) hiff x (choraPushEnv y_1 env) cEnv) ↔ _
  simp only [iffF_eval M trPred, existsF_eval M trPred, andF, ChoraEvalWith,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 1) (by omega)),
    zeroF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 2) (by omega)),
    objLookupF_eval M trPred (liftTerm 2 EC') (var 0) (var 1)
      (wellScoped_liftTerm 2 hEC') (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_var (d := dep + 2) (k := 1) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC' _ hEC', choraEvalTerm_proof_irrel M dep y _ hy]
  constructor
  · intro H z
    have hz := H (baseObj M z) rfl
    constructor
    · intro hsl
      apply hz.1
      refine ⟨baseObj M (M.natEmbed 0), rfl, 0, z, rfl, rfl, hsl⟩
    · intro heq
      rcases hz.2 heq with ⟨y2, hy20, kv, yv, hy2k, hy1y, hs⟩
      have hkv : kv = 0 := (M.natEmbed_inj (baseObj_injective M
        (hy20.symm.trans hy2k))).symm
      have hzy : z = yv := baseObj_injective M hy1y
      simpa [hkv, hzy] using hs
  · intro H y1 hy1
    constructor
    · rintro ⟨y2, hy20, kv, yv, hy2k, hy1y, hs⟩
      have hkv : kv = 0 := (M.natEmbed_inj (baseObj_injective M
        (hy20.symm.trans hy2k))).symm
      have hs0 : ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) 0 yv := by
        simpa [hkv] using hs
      exact hy1y.trans ((H yv).1 hs0)
    · intro heq
      rcases exists_baseObj_of_zero hy1 with ⟨yv, hyv⟩
      subst hyv
      have hs : ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) 0 yv :=
        (H yv).2 heq
      exact ⟨baseObj M (M.natEmbed 0), rfl, 0, yv, rfl, rfl, hs⟩

private theorem jointPushObjShiftF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true) (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushObjShiftF EC EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushObjShiftF EC EC') h x env cEnv ↔
      ∀ (k : ℕ) (z : M.Carrier),
        ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) (k + 1) z ↔
          ObjLookupSem M (ChoraEvalTerm M EC hEC x env) k z := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
    (iffF (objLookupF (liftTerm 3 EC') (var 1) (var 0))
      (objLookupF (liftTerm 3 EC) (var 2) (var 0)))
  have hb : WellScopedChora (dep + 3) 0 body = true := by
    dsimp only [body]
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
    · apply iffF_wellScoped
      · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
          (wellScoped_var (d := dep + 3) (by omega))
      · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
          (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (by omega))
  have hAnt : WellScopedChora (dep + 3) 0
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) = true := by
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
    · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
  have hCons : WellScopedChora (dep + 3) 0
      (iffF (objLookupF (liftTerm 3 EC') (var 1) (var 0))
        (objLookupF (liftTerm 3 EC) (var 2) (var 0))) = true := by
    apply iffF_wellScoped
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
  let hFor2 : WellScopedChora (dep + 2) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor1 : WellScopedChora (dep + 1) 0 (forallF (forallF body)) = true := forallF_wellScoped hFor2
  let hShift : WellScopedChora dep 0 (forallF (forallF (forallF body))) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (jointPushObjShiftF EC EC') h hShift x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) hShift x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ i :
    HigherObj M.Carrier, ChoraEvalWith M trPred (forallF (forallF body)) hFor1 x
      (choraPushEnv i env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' : HigherObj M.Carrier),
    ChoraEvalWith M trPred (forallF body) hFor2 x
      (choraPushEnv i' (choraPushEnv i env)) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred body hb x
      (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [body, impF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) hAnt x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv →
      ChoraEvalWith M trPred
        (iffF (objLookupF (liftTerm 3 EC') (var 1) (var 0))
          (objLookupF (liftTerm 3 EC) (var 2) (var 0))) hCons x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [andF_eval M trPred, iffF_eval M trPred]
  simp only [stdNatF_eval M trPred (var 2) _ (wellScoped_var (d := dep + 3) (k := 2) (by omega)),
    succF_eval M trPred (var 2) (var 1) _
      (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      (wellScoped_var (d := dep + 3) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 3) (by omega)),
    objLookupF_eval M trPred (liftTerm 3 EC') (var 1) (var 0)
      (wellScoped_liftTerm 3 hEC') (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      (wellScoped_var (d := dep + 3) (by omega)),
    objLookupF_eval M trPred (liftTerm 3 EC) (var 2) (var 0)
      (wellScoped_liftTerm 3 hEC) (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      (wellScoped_var (d := dep + 3) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC _ hEC,
    choraEvalTerm_proof_irrel M dep EC' _ hEC']
  constructor
  · intro H k z
    have hif := H (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed (k + 1)))
      (baseObj M z) ⟨⟨k, rfl⟩, ⟨rfl, rfl, fun w => succObj_iff_base M k w⟩, rfl⟩
    constructor
    · intro hl
      rcases hif.1 ⟨k + 1, z, rfl, rfl, hl⟩ with ⟨kv, yv, h1, h2, hlook⟩
      have hkv : k = kv := M.natEmbed_inj (baseObj_injective M h1)
      have hyv : z = yv := baseObj_injective M h2
      simpa [hkv, hyv] using hlook
    · intro hl
      rcases hif.2 ⟨k, z, rfl, rfl, hl⟩ with ⟨kv, yv, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hyv : yv = z := (baseObj_injective M h2).symm
      simpa [hkv, hyv] using hlook
  · intro H i i' zObj hant
    rcases hant with ⟨hstd, hsucc, hz⟩
    rcases hstd with ⟨k, rfl⟩
    have hi' : i' = baseObj M (M.natEmbed (k + 1)) :=
      succObj_eq_of_base_left M (u := baseObj M (M.natEmbed k)) rfl hsucc
    rcases exists_baseObj_of_zero hz with ⟨yv, hyvObj⟩
    rw [hi', hyvObj]
    constructor
    · rintro ⟨kv, yy, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : yy = yv := (baseObj_injective M h2).symm
      have hlook' : ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) (k + 1) yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k, yv, rfl, rfl, (H k yv).1 hlook'⟩
    · rintro ⟨kv, yy, h1, h2, hlook⟩
      have hkv : kv = k := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : yy = yv := (baseObj_injective M h2).symm
      have hlook' : ObjLookupSem M (ChoraEvalTerm M EC hEC x env) k yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k + 1, yv, rfl, rfl, (H k yv).2 hlook'⟩

private theorem jointPushObjClsInvF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true) (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushObjClsInvF EC EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushObjClsInvF EC EC') h x env cEnv ↔
      ∀ (j : ℕ) (z : M.Carrier),
        ClsLookupSem M (ChoraEvalTerm M EC' hEC' x env) j z ↔
          ClsLookupSem M (ChoraEvalTerm M EC hEC x env) j z := by
  let body : ChoraFormula := iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
    (clsLookupF (liftTerm 2 EC) (var 1) (var 0))
  have hb : WellScopedChora (dep + 2) 0 body = true := by
    dsimp only [body]
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  let hFor1 : WellScopedChora (dep + 1) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor0 : WellScopedChora dep 0 (forallF (forallF body)) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (jointPushObjClsInvF EC EC') h hFor0 x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF body)) hFor0 x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ jObj : HigherObj M.Carrier,
    ChoraEvalWith M trPred (forallF body) hFor1 x (choraPushEnv jObj env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (jObj zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred
      body hb x
      (choraPushEnv zObj (choraPushEnv jObj env)) cEnv) ↔ _
  dsimp only [body]
  simp only [iffF_eval M trPred,
    clsLookupF_eval M trPred (liftTerm 2 EC') (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC') (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    clsLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC) (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC _ hEC,
    choraEvalTerm_proof_irrel M dep EC' _ hEC']
  constructor
  · intro H j z
    have h := H (baseObj M (M.natEmbed j)) (baseObj M z)
    constructor
    · intro hl
      rcases h.1 ⟨j, z, rfl, rfl, hl⟩ with ⟨jv, zv, hj, hz, hl'⟩
      have hj' : jv = j := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hz' : zv = z := (baseObj_injective M hz).symm
      simpa [hj', hz'] using hl'
    · intro hl
      rcases h.2 ⟨j, z, rfl, rfl, hl⟩ with ⟨jv, zv, hj, hz, hl'⟩
      have hj' : jv = j := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hz' : zv = z := (baseObj_injective M hz).symm
      simpa [hj', hz'] using hl'
  · intro H jObj zObj
    constructor
    · rintro ⟨jv, zv, hj, hz, hl⟩
      exact ⟨jv, zv, hj, hz, (H jv zv).1 hl⟩
    · rintro ⟨jv, zv, hj, hz, hl⟩
      exact ⟨jv, zv, hj, hz, (H jv zv).2 hl⟩

theorem jointPushObjF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC y EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true)
    (hy : WellScopedChoraTerm dep y = true)
    (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushObjF EC y EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushObjF EC y EC') h x env cEnv ↔
      ∃ yv : M.Carrier, ChoraEvalTerm M y hy x env = baseObj M yv ∧
        JointPushObjSem M (ChoraEvalTerm M EC hEC x env) yv
          (ChoraEvalTerm M EC' hEC' x env) := by
  have h' : WellScopedChora dep 0 (andF (baseF y)
      (andF (jointPushObjAtZeroF EC' y)
        (andF (jointPushObjShiftF EC EC') (jointPushObjClsInvF EC EC')))) = true := by
    simpa only [jointPushObjF] using h
  rw [choraEvalWith_proof_irrel M trPred (jointPushObjF EC y EC') h h' x env cEnv]
  delta jointPushObjF
  simp only [andF_eval M trPred,
    baseF_eval M trPred y _ hy,
    jointPushObjAtZeroF_eval M trPred EC' y hEC' hy _ x env cEnv,
    jointPushObjShiftF_eval M trPred EC EC' hEC hEC' _ x env cEnv,
    jointPushObjClsInvF_eval M trPred EC EC' hEC hEC' _ x env cEnv]
  constructor
  · rintro ⟨hy0, hzero, hshift, hcls⟩
    rcases exists_baseObj_of_zero hy0 with ⟨yv, hyv⟩
    refine ⟨yv, hyv, ?_, hshift, hcls⟩
    intro z
    rw [hzero z, hyv]
    exact (baseObj_injective M).eq_iff
  · rintro ⟨yv, hyv, hzero, hshift, hcls⟩
    refine ⟨?_, ?_, hshift, hcls⟩
    · rw [hyv]; rfl
    · intro z
      rw [hyv]
      rw [hzero z]
      exact (baseObj_injective M).eq_iff.symm

theorem jointPushObjSem_matches (M : UniverseModel.{u}) {d : ℕ}
    {EC EC' : HigherObj M.Carrier} {env : Fin d → M.Carrier} {y : M.Carrier}
    (H : JointPushObjSem M EC y EC') (Henv : JointObjMatchesExact M EC env) :
    JointObjMatchesExact M EC' (Fin.cases y env) := by
  intro k z
  cases k with
  | zero =>
      rw [H.1 z]
      constructor
      · intro hz
        exact ⟨Nat.zero_lt_succ d, by simpa using hz⟩
      · rintro ⟨_, hz⟩
        simpa using hz
  | succ k =>
      rw [H.2.1 k z, Henv k z]
      constructor
      · rintro ⟨hlt, hz⟩
        refine ⟨by omega, ?_⟩
        rw [hz]
        have hfin : (⟨k + 1, (by omega : k + 1 < d + 1)⟩ : Fin (d + 1)) =
            Fin.succ (⟨k, hlt⟩ : Fin d) := Fin.ext rfl
        rw [hfin]
        rfl
      · rintro ⟨hlt', hz⟩
        refine ⟨by omega, ?_⟩
        rw [hz]
        have hfin : (⟨k + 1, hlt'⟩ : Fin (d + 1)) =
            Fin.succ (⟨k, (by omega : k < d)⟩ : Fin d) := Fin.ext rfl
        rw [hfin]
        rfl

theorem clsLookupSem_jointEnvObj_iff (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop))
    (j : ℕ) (z : M.Carrier) :
    ClsLookupSem M (jointEnvObj M env cEnv) j z ↔
      ∃ h : j < cd, cEnv ⟨j, h⟩ z := by
  unfold ClsLookupSem EnvLookupSem
  constructor
  · rintro ⟨p, hp, hsem⟩
    rcases (mem_jointEnvObj_kPair_iff M env cEnv p).1 hp with ⟨i, rfl⟩ | ⟨j', w, hw, rfl⟩
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * i.val)) (env i))
      have hk : 2 * j + 1 = 2 * i.val := M.natEmbed_inj huniq.1
      omega
    · have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * j'.val + 1)) w)
      have hk : 2 * j + 1 = 2 * j'.val + 1 := M.natEmbed_inj huniq.1
      have hj : j = j'.val := by omega
      refine ⟨by omega, ?_⟩
      have hz : z = w := huniq.2
      rw [hz]
      have hfin : (⟨j, by omega⟩ : Fin cd) = j' := Fin.ext hj
      rw [hfin]
      exact hw
  · rintro ⟨h, hz⟩
    refine ⟨kPairObj M (M.natEmbed (2 * j + 1)) z,
      (mem_jointEnvObj_kPair_iff M env cEnv _).2 (Or.inr ⟨⟨j, h⟩, z, hz, rfl⟩),
      isKPairSem_kPairObj M (M.natEmbed (2 * j + 1)) z⟩

theorem jointPushObjSem_jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop)) (y : M.Carrier) :
    JointPushObjSem M (jointEnvObj M env cEnv) y
      (jointEnvObj M (Fin.cases y env) cEnv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hlook
      rcases (jointObjMatchesExact_jointEnvObj M (Fin.cases y env) cEnv 0 z).1 hlook with
        ⟨h, hz⟩
      simpa using hz
    · intro hz
      exact (jointObjMatchesExact_jointEnvObj M (Fin.cases y env) cEnv 0 z).2
        ⟨by omega, by simpa using hz⟩
  · intro k z
    rw [jointObjMatchesExact_jointEnvObj M (Fin.cases y env) cEnv (k + 1) z,
      jointObjMatchesExact_jointEnvObj M env cEnv k z]
    constructor
    · rintro ⟨hlt, hz⟩
      refine ⟨by omega, ?_⟩
      rw [hz]
      have hfin : (⟨k + 1, hlt⟩ : Fin (d + 1)) =
          Fin.succ (⟨k, (by omega : k < d)⟩ : Fin d) := Fin.ext rfl
      rw [hfin]
      rfl
    · rintro ⟨hlt, hz⟩
      refine ⟨by omega, ?_⟩
      rw [hz]
      have hfin : (⟨k + 1, (by omega : k + 1 < d + 1)⟩ : Fin (d + 1)) =
          Fin.succ (⟨k, hlt⟩ : Fin d) := Fin.ext rfl
      rw [hfin]
      rfl
  · intro j z
    rw [clsLookupSem_jointEnvObj_iff M (Fin.cases y env) cEnv j z,
      clsLookupSem_jointEnvObj_iff M env cEnv j z]

/-! ## Pushing a class into a joint environment -/

def jointPushClsObjInvF (EC EC' : ChoraTerm) : ChoraFormula :=
  forallF (forallF (iffF (objLookupF (liftTerm 2 EC') (var 1) (var 0))
    (objLookupF (liftTerm 2 EC) (var 1) (var 0))))

def jointPushClsAtZeroF (EC' C : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF (andF (zeroF (var 1)) (baseF (var 0)))
    (iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
      (.m (var 0) (liftTerm 2 C)))))

def jointPushClsShiftF (EC EC' : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
    (iffF (clsLookupF (liftTerm 3 EC') (var 1) (var 0))
      (clsLookupF (liftTerm 3 EC) (var 2) (var 0))))))

def jointPushClsF (EC C EC' : ChoraTerm) : ChoraFormula :=
  andF (jointPushClsObjInvF EC EC')
    (andF (jointPushClsAtZeroF EC' C) (jointPushClsShiftF EC EC'))

def JointPushClsSem (M : UniverseModel.{u}) (EC : HigherObj M.Carrier)
    (C : HigherObj M.Carrier) (EC' : HigherObj M.Carrier) : Prop :=
  (∀ (j : ℕ) (z : M.Carrier), ObjLookupSem M EC' j z ↔ ObjLookupSem M EC j z) ∧
    (∀ z : M.Carrier, ClsLookupSem M EC' 0 z ↔ higherMem M (baseObj M z) C) ∧
    (∀ (j : ℕ) (z : M.Carrier),
      ClsLookupSem M EC' (j + 1) z ↔ ClsLookupSem M EC j z)

private theorem jointPushClsObjInvF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true) (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushClsObjInvF EC EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushClsObjInvF EC EC') h x env cEnv ↔
      ∀ (j : ℕ) (z : M.Carrier),
        ObjLookupSem M (ChoraEvalTerm M EC' hEC' x env) j z ↔
          ObjLookupSem M (ChoraEvalTerm M EC hEC x env) j z := by
  let body : ChoraFormula := iffF (objLookupF (liftTerm 2 EC') (var 1) (var 0))
    (objLookupF (liftTerm 2 EC) (var 1) (var 0))
  have hb : WellScopedChora (dep + 2) 0 body = true := by
    dsimp only [body]
    apply iffF_wellScoped
    · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  let hFor1 : WellScopedChora (dep + 1) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor0 : WellScopedChora dep 0 (forallF (forallF body)) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (jointPushClsObjInvF EC EC') h hFor0 x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF body)) hFor0 x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ iObj : HigherObj M.Carrier,
    ChoraEvalWith M trPred (forallF body) hFor1 x (choraPushEnv iObj env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (iObj zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred body hb x
      (choraPushEnv zObj (choraPushEnv iObj env)) cEnv) ↔ _
  dsimp only [body]
  simp only [iffF_eval M trPred,
    objLookupF_eval M trPred (liftTerm 2 EC') (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC') (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    objLookupF_eval M trPred (liftTerm 2 EC) (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC) (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC _ hEC,
    choraEvalTerm_proof_irrel M dep EC' _ hEC']
  constructor
  · intro H j z
    have h := H (baseObj M (M.natEmbed j)) (baseObj M z)
    constructor
    · intro hl
      rcases h.1 ⟨j, z, rfl, rfl, hl⟩ with ⟨jv, zv, hj, hz, hs⟩
      have hj' : jv = j := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hz' : zv = z := (baseObj_injective M hz).symm
      simpa [hj', hz'] using hs
    · intro hl
      rcases h.2 ⟨j, z, rfl, rfl, hl⟩ with ⟨jv, zv, hj, hz, hs⟩
      have hj' : jv = j := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hz' : zv = z := (baseObj_injective M hz).symm
      simpa [hj', hz'] using hs
  · intro H iObj zObj
    constructor
    · rintro ⟨jv, zv, hj, hz, hs⟩
      refine ⟨jv, zv, hj, hz, ?_⟩
      exact (H jv zv).1 hs
    · rintro ⟨jv, zv, hj, hz, hs⟩
      refine ⟨jv, zv, hj, hz, ?_⟩
      exact (H jv zv).2 hs

private theorem jointPushClsAtZeroF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC' C : ChoraTerm)
    (hEC' : WellScopedChoraTerm dep EC' = true) (hC : WellScopedChoraTerm dep C = true)
    (h : WellScopedChora dep 0 (jointPushClsAtZeroF EC' C) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushClsAtZeroF EC' C) h x env cEnv ↔
      ∀ z : M.Carrier, ClsLookupSem M (ChoraEvalTerm M EC' hEC' x env) 0 z ↔
        higherMem M (baseObj M z) (ChoraEvalTerm M C hC x env) := by
  let body : ChoraFormula := impF (andF (zeroF (var 1)) (baseF (var 0)))
    (iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
      (.m (var 0) (liftTerm 2 C)))
  have hb : WellScopedChora (dep + 2) 0 body = true := by
    dsimp only [body]
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
    · apply iffF_wellScoped
      · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
          (wellScoped_var (d := dep + 2) (k := 1) (by omega))
          (wellScoped_var (d := dep + 2) (by omega))
      · exact memF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
          (wellScoped_liftTerm 2 hC)
  let hFor1 : WellScopedChora (dep + 1) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor0 : WellScopedChora dep 0 (forallF (forallF body)) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (jointPushClsAtZeroF EC' C) h hFor0 x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF body)) hFor0 x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ iObj : HigherObj M.Carrier,
    ChoraEvalWith M trPred (forallF body) hFor1 x (choraPushEnv iObj env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (iObj zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred body hb x
      (choraPushEnv zObj (choraPushEnv iObj env)) cEnv) ↔ _
  dsimp only [body]
  simp only [impF_eval M trPred, andF_eval M trPred,
    zeroF_eval M trPred (var 1) _ (wellScoped_var (d := dep + 2) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 2) (by omega))]
  have hiff : WellScopedChora (dep + 2) 0
      (iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
        (.m (var 0) (liftTerm 2 C))) = true := by
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · exact memF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
        (wellScoped_liftTerm 2 hC)
  change (∀ (iObj zObj : HigherObj M.Carrier),
      iObj = baseObj M (M.natEmbed 0) ∧ zObj.fst = 0 →
        ChoraEvalWith M trPred
          (iffF (clsLookupF (liftTerm 2 EC') (var 1) (var 0))
            (ChoraFormula.m (var 0) (liftTerm 2 C))) hiff x
          (choraPushEnv zObj (choraPushEnv iObj env)) cEnv) ↔ _
  simp only [iffF_eval M trPred,
    clsLookupF_eval M trPred (liftTerm 2 EC') (var 1) (var 0)
      (wellScoped_liftTerm 2 hEC') (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)),
    ChoraEvalWith,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC' _ hEC',
    choraEvalTerm_proof_irrel M dep C _ hC]
  constructor
  · intro H z
    have hz := H (baseObj M (M.natEmbed 0)) (baseObj M z) ⟨rfl, rfl⟩
    constructor
    · intro hsl
      apply hz.1
      exact ⟨0, z, rfl, rfl, hsl⟩
    · intro heq
      rcases hz.2 heq with ⟨jv, zv, hj, hz', hs⟩
      have hjv : jv = 0 := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hzv : z = zv := baseObj_injective M hz'
      simpa [hjv, hzv] using hs
  · intro H iObj zObj hant
    rcases hant with ⟨hj0, hz0⟩
    rcases exists_baseObj_of_zero hz0 with ⟨z, hz⟩
    rw [hz] at *
    rw [hj0]
    constructor
    · rintro ⟨jv, zv, hj, hz', hs⟩
      have hjv : jv = 0 := (M.natEmbed_inj (baseObj_injective M hj)).symm
      have hzv : zv = z := (baseObj_injective M hz').symm
      have hs' : ClsLookupSem M (ChoraEvalTerm M EC' hEC' x env) 0 z := by
        simpa [hjv, hzv] using hs
      exact (H z).1 hs'
    · intro hh
      exact ⟨0, z, rfl, rfl, (H z).2 hh⟩

private theorem jointPushClsShiftF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true) (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushClsShiftF EC EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushClsShiftF EC EC') h x env cEnv ↔
      ∀ (j : ℕ) (z : M.Carrier),
        ClsLookupSem M (ChoraEvalTerm M EC' hEC' x env) (j + 1) z ↔
          ClsLookupSem M (ChoraEvalTerm M EC hEC x env) j z := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
    (iffF (clsLookupF (liftTerm 3 EC') (var 1) (var 0))
      (clsLookupF (liftTerm 3 EC) (var 2) (var 0)))
  have hb : WellScopedChora (dep + 3) 0 body = true := by
    dsimp only [body]
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
    · apply iffF_wellScoped
      · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
          (wellScoped_var (d := dep + 3) (by omega))
      · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
          (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (by omega))
  have hAnt : WellScopedChora (dep + 3) 0
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) = true := by
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
    · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
  have hCons : WellScopedChora (dep + 3) 0
      (iffF (clsLookupF (liftTerm 3 EC') (var 1) (var 0))
        (clsLookupF (liftTerm 3 EC) (var 2) (var 0))) = true := by
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
  let hFor2 : WellScopedChora (dep + 2) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor1 : WellScopedChora (dep + 1) 0 (forallF (forallF body)) = true := forallF_wellScoped hFor2
  let hShift : WellScopedChora dep 0 (forallF (forallF (forallF body))) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (jointPushClsShiftF EC EC') h hShift x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) hShift x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ i :
    HigherObj M.Carrier, ChoraEvalWith M trPred (forallF (forallF body)) hFor1 x
      (choraPushEnv i env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' : HigherObj M.Carrier),
    ChoraEvalWith M trPred (forallF body) hFor2 x
      (choraPushEnv i' (choraPushEnv i env)) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred body hb x
      (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [body, impF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) hAnt x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv →
      ChoraEvalWith M trPred
        (iffF (clsLookupF (liftTerm 3 EC') (var 1) (var 0))
          (clsLookupF (liftTerm 3 EC) (var 2) (var 0))) hCons x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [andF_eval M trPred, iffF_eval M trPred]
  simp only [stdNatF_eval M trPred (var 2) _ (wellScoped_var (d := dep + 3) (k := 2) (by omega)),
    succF_eval M trPred (var 2) (var 1) _
      (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      (wellScoped_var (d := dep + 3) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := dep + 3) (by omega)),
    clsLookupF_eval M trPred (liftTerm 3 EC') (var 1) (var 0)
      (wellScoped_liftTerm 3 hEC') (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      (wellScoped_var (d := dep + 3) (by omega)),
    clsLookupF_eval M trPred (liftTerm 3 EC) (var 2) (var 0)
      (wellScoped_liftTerm 3 hEC) (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      (wellScoped_var (d := dep + 3) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M dep EC _ hEC,
    choraEvalTerm_proof_irrel M dep EC' _ hEC']
  constructor
  · intro H k z
    have hif := H (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed (k + 1)))
      (baseObj M z) ⟨⟨k, rfl⟩, ⟨rfl, rfl, fun w => succObj_iff_base M k w⟩, rfl⟩
    constructor
    · intro hl
      rcases hif.1 ⟨k + 1, z, rfl, rfl, hl⟩ with ⟨kv, zv, h1, h2, hlook⟩
      have hkv : kv = k := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hyv : zv = z := (baseObj_injective M h2).symm
      simpa [hkv, hyv] using hlook
    · intro hl
      rcases hif.2 ⟨k, z, rfl, rfl, hl⟩ with ⟨kv, zv, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hyv : zv = z := (baseObj_injective M h2).symm
      simpa [hkv, hyv] using hlook
  · intro H i i' zObj hant
    rcases hant with ⟨hstd, hsucc, hz⟩
    rcases hstd with ⟨k, rfl⟩
    have hi' : i' = baseObj M (M.natEmbed (k + 1)) :=
      succObj_eq_of_base_left M (u := baseObj M (M.natEmbed k)) rfl hsucc
    rcases exists_baseObj_of_zero hz with ⟨yv, hyvObj⟩
    rw [hi', hyvObj]
    constructor
    · rintro ⟨kv, zv, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : zv = yv := (baseObj_injective M h2).symm
      have hlook' : ClsLookupSem M (ChoraEvalTerm M EC' hEC' x env) (k + 1) yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k, yv, rfl, rfl, (H k yv).1 hlook'⟩
    · rintro ⟨kv, zv, h1, h2, hlook⟩
      have hkv : kv = k := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : zv = yv := (baseObj_injective M h2).symm
      have hlook' : ClsLookupSem M (ChoraEvalTerm M EC hEC x env) k yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k + 1, yv, rfl, rfl, (H k yv).2 hlook'⟩

theorem jointPushClsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (EC C EC' : ChoraTerm)
    (hEC : WellScopedChoraTerm dep EC = true)
    (hC : WellScopedChoraTerm dep C = true)
    (hEC' : WellScopedChoraTerm dep EC' = true)
    (h : WellScopedChora dep 0 (jointPushClsF EC C EC') = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (jointPushClsF EC C EC') h x env cEnv ↔
      JointPushClsSem M (ChoraEvalTerm M EC hEC x env)
        (ChoraEvalTerm M C hC x env) (ChoraEvalTerm M EC' hEC' x env) := by
  have h' : WellScopedChora dep 0
      (andF (jointPushClsObjInvF EC EC')
        (andF (jointPushClsAtZeroF EC' C) (jointPushClsShiftF EC EC'))) = true := by
    simpa only [jointPushClsF] using h
  rw [choraEvalWith_proof_irrel M trPred (jointPushClsF EC C EC') h h' x env cEnv]
  delta jointPushClsF
  simp only [andF_eval M trPred,
    jointPushClsObjInvF_eval M trPred EC EC' hEC hEC' _ x env cEnv,
    jointPushClsAtZeroF_eval M trPred EC' C hEC' hC _ x env cEnv,
    jointPushClsShiftF_eval M trPred EC EC' hEC hEC' _ x env cEnv]
  exact Iff.rfl

theorem jointPushClsSem_matches (M : UniverseModel.{u}) {cd : ℕ}
    {EC C EC' : HigherObj M.Carrier} (H : JointPushClsSem M EC C EC') :
    clsEnvOf M EC' (cd + 1) =
      Fin.cases (fun z => higherMem M (baseObj M z) C) (clsEnvOf M EC cd) := by
  funext j z
  refine Fin.cases ?_ ?_ j
  · exact propext (H.2.1 z)
  · intro i
    exact propext (H.2.2 i.val z)

theorem jointPushClsSem_jointEnvObj (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop))
    (C : HigherObj M.Carrier) :
    JointPushClsSem M (jointEnvObj M env cEnv) C
      (jointEnvObj M env (Fin.cases (fun z => higherMem M (baseObj M z) C) cEnv)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z
    rw [jointObjMatchesExact_jointEnvObj M env (Fin.cases (fun z => higherMem M (baseObj M z) C) cEnv) j z,
      jointObjMatchesExact_jointEnvObj M env cEnv j z]
  · intro z
    rw [clsLookupSem_jointEnvObj_iff M env (Fin.cases (fun z => higherMem M (baseObj M z) C) cEnv) 0 z]
    constructor
    · rintro ⟨h, hz⟩
      simpa using hz
    · intro hh
      exact ⟨Nat.zero_lt_succ cd, by simpa using hh⟩
  · intro j z
    rw [clsLookupSem_jointEnvObj_iff M env
        (Fin.cases (fun z => higherMem M (baseObj M z) C) cEnv) (j + 1) z,
      clsLookupSem_jointEnvObj_iff M env cEnv j z]
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨by omega, by simpa using hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨by omega, by simpa using hz⟩

def mkClassObj (M : UniverseModel.{u}) (P : M.Carrier → Prop) : HigherObj M.Carrier :=
  ⟨1, ⟨0, P⟩⟩

theorem mem_baseObj_mkClassObj (M : UniverseModel.{u}) (P : M.Carrier → Prop)
    (z : M.Carrier) :
    higherMem M (baseObj M z) (mkClassObj M P) ↔ P z := by
  simp [mkClassObj, baseObj]

theorem jointPushClsSem_jointEnvObj_class (M : UniverseModel.{u}) {d cd : ℕ}
    (env : Fin d → M.Carrier) (cEnv : Fin cd → (M.Carrier → Prop))
    (P : M.Carrier → Prop) :
    JointPushClsSem M (jointEnvObj M env cEnv) (mkClassObj M P)
      (jointEnvObj M env (Fin.cases P cEnv)) := by
  have h := jointPushClsSem_jointEnvObj M env cEnv (mkClassObj M P)
  have hfun : (fun z => higherMem M (baseObj M z) (mkClassObj M P)) = P := by
    funext z
    exact propext (mem_baseObj_mkClassObj M P z)
  rw [hfun] at h
  exact h

/-! ## The MK satisfaction atom over a `rec5F` record -/

def mkFormSatF (lvl fc a EC : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 0))
    (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
        (var 0) (var 0) (liftTerm 2 EC))
      (cMemF .z (var 1)))))

def MKFormSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (lvl fc : ℕ) (a : M.Carrier) (EC : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed lvl) (M.natEmbed fc) a (M.natEmbed 0) (M.natEmbed 0) EC ∧ S r

theorem mkFormSatF_wellScoped {dep : ℕ} {lvl fc a EC : ChoraTerm}
    (hlvl : WellScopedChoraTerm dep lvl = true)
    (hfc : WellScopedChoraTerm dep fc = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hEC : WellScopedChoraTerm dep EC = true) :
    WellScopedChora dep 1 (mkFormSatF lvl fc a EC) = true := by
  unfold mkFormSatF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hlvl) (wellScoped_liftTerm 2 hfc)
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_var (d := dep + 2) (by omega)) (wellScoped_liftTerm 2 hEC)
  · simp [cMemF, WellScopedChora, ChoraIndex.toNat,
      wellScoped_var (d := dep + 2) (k := 1) (by omega)]

theorem mkFormSatF_noTr (lvl fc a EC : ChoraTerm) :
    noTr (mkFormSatF lvl fc a EC) = true := by
  simp [mkFormSatF, existsF, andF, noTr, zeroF_noTr, rec5F_noTr, cMemF]

theorem mkFormSatF_len_le (lvl fc a EC : ChoraTerm) :
    (mkFormSatF lvl fc a EC).len ≤
      100000000 * ((encodeChoraTerm lvl).length + (encodeChoraTerm fc).length +
        (encodeChoraTerm a).length + (encodeChoraTerm EC).length) + 5000000000 := by
  have hz := zeroF_len_le (var 0)
  have hrec := rec5F_len_le (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
    (var 0) (var 0) (liftTerm 2 EC)
  have hlvl := liftTerm_len_le 2 lvl
  have hfc := liftTerm_len_le 2 fc
  have ha := liftTerm_len_le 2 a
  have hE := liftTerm_len_le 2 EC
  have h0 := var_len 0
  have h1 := var_len 1
  have hcm : (cMemF .z (var 1)).len = 5 := by
    simp [cMemF, ChoraFormula.len, ChoraFormula.encode, encodeChoraIdx,
      encodeChoraTerm, encodeChoraIdx_len, var, idxOfNat, ChoraIndex.toNat,
      encodeChoraIdx]
  simp only [mkFormSatF, existsF_len, andF_len, hcm]
  omega

theorem mkFormSatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (lvl fc a EC : ChoraTerm)
    (hlvl : WellScopedChoraTerm dep lvl = true)
    (hfc : WellScopedChoraTerm dep fc = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hEC : WellScopedChoraTerm dep EC = true)
    (h : WellScopedChora dep 1 (mkFormSatF lvl fc a EC) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) (lv fv : ℕ) (av : M.Carrier)
    (hlv : ChoraEvalTerm M lvl hlvl x env = baseObj M (M.natEmbed lv))
    (hfv : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed fv))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av) :
    ChoraEvalWith M trPred (mkFormSatF lvl fc a EC) h x env cEnv ↔
      MKFormSatSem M (cEnv ⟨0, by omega⟩) lv fv av
        (ChoraEvalTerm M EC hEC x env) := by
  have h' : WellScopedChora dep 1
      (existsF (existsF (andF (zeroF (var 0))
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1)))))) = true := by
    simpa only [mkFormSatF] using h
  rw [choraEvalWith_proof_irrel M trPred (mkFormSatF lvl fc a EC) h h' x env cEnv]
  delta mkFormSatF
  have hex1 : WellScopedChora (dep + 1) 1
      (existsF (andF (zeroF (var 0))
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1))))) = true := wf_existsF_body h'
  have hbody : WellScopedChora (dep + 2) 1
      (andF (zeroF (var 0))
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1)))) = true := wf_existsF_body hex1
  simp only [existsF_eval M trPred]
  change (∃ rObj : HigherObj M.Carrier, ChoraEvalWith M trPred
      (existsF (andF (zeroF (var 0))
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1))))) hex1 x (choraPushEnv rObj env) cEnv) ↔ _
  simp only [existsF_eval M trPred]
  change (∃ (rObj zObj : HigherObj M.Carrier), ChoraEvalWith M trPred
      (andF (zeroF (var 0))
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1)))) hbody x
      (choraPushEnv zObj (choraPushEnv rObj env)) cEnv) ↔ _
  have hZeroP : WellScopedChora (dep + 2) 1 (zeroF (var 0)) = true :=
    wf_andF_left hbody
  have hRestP : WellScopedChora (dep + 2) 1
      (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
          (var 0) (var 0) (liftTerm 2 EC))
        (cMemF .z (var 1))) = true := wf_andF_right hbody
  have hRecP : WellScopedChora (dep + 2) 1
      (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
        (var 0) (var 0) (liftTerm 2 EC)) = true := wf_andF_left hRestP
  have hMemP : WellScopedChora (dep + 2) 1 (cMemF .z (var 1)) = true :=
    wf_andF_right hRestP
  have hvar0 : WellScopedChoraTerm (dep + 2) (var 0) = true :=
    wellScoped_var (d := dep + 2) (by omega)
  have hvar1 : WellScopedChoraTerm (dep + 2) (var 1) = true :=
    wellScoped_var (d := dep + 2) (k := 1) (by omega)
  have hZeroP0 : WellScopedChora (dep + 2) 0 (zeroF (var 0)) = true :=
    zeroF_wellScoped hvar0
  have hRecP0 : WellScopedChora (dep + 2) 0
      (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
        (var 0) (var 0) (liftTerm 2 EC)) = true :=
    rec5F_wellScoped hvar1 (wellScoped_liftTerm 2 hlvl) (wellScoped_liftTerm 2 hfc)
      (wellScoped_liftTerm 2 ha) hvar0 hvar0 (wellScoped_liftTerm 2 hEC)
  constructor
  · rintro ⟨rObj, zObj, hEval⟩
    have hEvalC : ChoraEvalWith M trPred
        (andF (zeroF (var 0))
          (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
              (var 0) (var 0) (liftTerm 2 EC))
            (cMemF .z (var 1)))) hbody x
        (choraPushEnv zObj (choraPushEnv rObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hbody x _ cEnv).1 hEval
    rw [andF_eval M trPred] at hEvalC
    have hzE : ChoraEvalWith M trPred (zeroF (var 0)) hZeroP x
        (choraPushEnv zObj (choraPushEnv rObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hZeroP x _ cEnv).1 hEvalC.1
    have hrestE : ChoraEvalWith M trPred
        (andF (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC))
          (cMemF .z (var 1))) hRestP x
        (choraPushEnv zObj (choraPushEnv rObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hRestP x _ cEnv).1 hEvalC.2
    rw [andF_eval M trPred] at hrestE
    have hrecE : ChoraEvalWith M trPred
        (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
          (var 0) (var 0) (liftTerm 2 EC)) hRecP x
        (choraPushEnv zObj (choraPushEnv rObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hRecP x _ cEnv).1 hrestE.1
    have hmemE : ChoraEvalWith M trPred (cMemF .z (var 1)) hMemP x
        (choraPushEnv zObj (choraPushEnv rObj env)) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hMemP x _ cEnv).1 hrestE.2
    have hzE0 : ChoraEvalWith M trPred (zeroF (var 0)) hZeroP0 x
        (choraPushEnv zObj (choraPushEnv rObj env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZeroP0 hZeroP x _ cEnv).1 hzE
    have hzEq : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv zObj (choraPushEnv rObj env)) = baseObj M (M.natEmbed 0) :=
      (zeroF_eval M trPred (var 0) hZeroP0 hvar0 x _ Fin.elim0).1 hzE0
    have hrecE0 : ChoraEvalWith M trPred
        (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
          (var 0) (var 0) (liftTerm 2 EC)) hRecP0 x
        (choraPushEnv zObj (choraPushEnv rObj env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred
        (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
          (var 0) (var 0) (liftTerm 2 EC)) hRecP0 hRecP x _ cEnv).1 hrecE
    rcases (rec5F_eval M trPred (var 1) (liftTerm 2 lvl) (liftTerm 2 fc)
      (liftTerm 2 a) (var 0) (var 0) (liftTerm 2 EC)
      hvar1 (wellScoped_liftTerm 2 hlvl) (wellScoped_liftTerm 2 hfc)
      (wellScoped_liftTerm 2 ha) hvar0 hvar0 (wellScoped_liftTerm 2 hEC)
      hRecP0 x _ Fin.elim0).1 hrecE0 with
      ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, hrecSem⟩
    have hcmE := (cMemF_eval_canon M trPred .z (var 1) hvar1 hMemP x _ cEnv).1 hmemE
    simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep lvl _ hlvl,
      choraEvalTerm_proof_irrel M dep fc _ hfc,
      choraEvalTerm_proof_irrel M dep a _ ha,
      choraEvalTerm_proof_irrel M dep EC _ hEC, hlv, hfv, hav] at ha0 ha1 ha2 ha3 ha4 hzEq hcmE
    have e0 : a0 = M.natEmbed lv :=
      (baseObj_injective M ha0).symm
    have e1 : a1 = M.natEmbed fv :=
      (baseObj_injective M ha1).symm
    have e2 : a2 = av := (baseObj_injective M ha2).symm
    have e3 : a3 = M.natEmbed 0 :=
      baseObj_injective M (ha3.symm.trans hzEq)
    have e4 : a4 = M.natEmbed 0 :=
      baseObj_injective M (ha4.symm.trans hzEq)
    refine ⟨rObj, ?_, ?_⟩
    · subst e0; subst e1; subst e2; subst e3; subst e4
      simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep EC _ hEC] at hrecSem
      exact hrecSem
    · exact hcmE
  · rintro ⟨rObj, hrecSem, hmem⟩
    refine ⟨rObj, baseObj M (M.natEmbed 0), ?_⟩
    refine (choraEvalWith_proof_irrel M trPred _ _ hbody x _ cEnv).2 ?_
    rw [andF_eval M trPred]
    constructor
    · apply (choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZeroP0 hZeroP x _ cEnv).2
      rw [zeroF_eval M trPred (var 0) hZeroP0 hvar0 x _ Fin.elim0]
      simp only [choraEvalTerm_var_zero]
    · rw [andF_eval M trPred]
      constructor
      · apply (choraEvalWith_cd_drop M trPred
          (rec5F (var 1) (liftTerm 2 lvl) (liftTerm 2 fc) (liftTerm 2 a)
            (var 0) (var 0) (liftTerm 2 EC)) hRecP0 hRecP x _ cEnv).2
        refine (rec5F_eval M trPred (var 1) (liftTerm 2 lvl) (liftTerm 2 fc)
          (liftTerm 2 a) (var 0) (var 0) (liftTerm 2 EC)
          hvar1 (wellScoped_liftTerm 2 hlvl) (wellScoped_liftTerm 2 hfc)
          (wellScoped_liftTerm 2 ha) hvar0 hvar0 (wellScoped_liftTerm 2 hEC)
          hRecP0 x _ Fin.elim0).2 ?_
        refine ⟨M.natEmbed lv, M.natEmbed fv, av, M.natEmbed 0, M.natEmbed 0,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep lvl _ hlvl]
          exact hlv
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep fc _ hfc]
          exact hfv
        · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep a _ ha]
          exact hav
        · simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep EC _ hEC,
            choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hrecSem
      · apply (choraEvalWith_proof_irrel M trPred _ _ hMemP x _ cEnv).2
        rw [cMemF_eval_canon M trPred .z (var 1) hvar1 hMemP x _ cEnv]
        simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        exact hmem
