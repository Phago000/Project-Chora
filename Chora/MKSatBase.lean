/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFDef
public import Chora.ChoraCDLift

/-!
# Base objects for the Stage 5A-2 MK satisfaction formula

This module fixes the decoders for set variables and class memberships, the
canonical satisfaction metaclass, and the nine semantic closure clauses.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The exact-length `wMkFormF` plug-in: the length is existentially bound. -/
def wMkFormAtF (allowTr : Bool) (c d cd : ChoraTerm) : ChoraFormula :=
  existsF (wMkFormF allowTr (liftTerm 1 c) (liftTerm 1 d)
    (liftTerm 1 cd) (var 0))

theorem wMkFormAtF_wellScoped (allowTr : Bool) {dep : ℕ} {c d cd : ChoraTerm}
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true) :
    WellScopedChora dep 0 (wMkFormAtF allowTr c d cd) = true := by
  unfold wMkFormAtF
  apply existsF_wellScoped
  exact wMkFormF_wellScoped allowTr (wellScoped_liftTerm 1 hc)
    (wellScoped_liftTerm 1 hd) (wellScoped_liftTerm 1 hcd)
    (wellScoped_var (d := dep + 1) (by omega))

theorem wMkFormAtF_noTr (allowTr : Bool) (c d cd : ChoraTerm) :
    noTr (wMkFormAtF allowTr c d cd) = true := by
  simp [wMkFormAtF, existsF, noTr, wMkFormF_noTr]

theorem wMkFormAtF_len_le (allowTr : Bool) (c d cd : ChoraTerm) :
    (wMkFormAtF allowTr c d cd).len ≤
      1000000 * ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm cd).length) + 400000000 := by
  have h := wMkFormF_len_le allowTr (liftTerm 1 c) (liftTerm 1 d)
    (liftTerm 1 cd) (var 0)
  have hc := liftTerm_len_le 1 c
  have hd := liftTerm_len_le 1 d
  have hcd := liftTerm_len_le 1 cd
  have h0 := var_len 0
  simp only [wMkFormAtF, existsF_len]
  omega

/-- Semantic value of a numeric MK variable code under a joint environment. -/
def MkVarEvalSem (M : UniverseModel.{u}) (vCode : ℕ) (a : M.Carrier)
    (E : HigherObj M.Carrier) (val : M.Carrier) : Prop :=
  (vCode = 0 ∧ val = a) ∨
    ∃ n : ℕ, vCode = n + 1 ∧ ObjLookupSem M E n val

/-- Object-language decoder for the value of an MK set variable. -/
def mkVarEvalF (vCode a E val : ChoraTerm) : ChoraFormula :=
  orF (andF (zeroF vCode) (.e val a))
    (existsF (andF (stdNatF (var 0))
      (andF (succF (var 0) (liftTerm 1 vCode))
        (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))))

theorem mkVarEvalF_wellScoped {dep : ℕ} {vCode a E val : ChoraTerm}
    (hv : WellScopedChoraTerm dep vCode = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hE : WellScopedChoraTerm dep E = true)
    (hval : WellScopedChoraTerm dep val = true) :
    WellScopedChora dep 0 (mkVarEvalF vCode a E val) = true := by
  unfold mkVarEvalF
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped hv
    · simpa [WellScopedChora] using And.intro hval ha
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hv)
    · exact objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
        (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hval)

theorem mkVarEvalF_noTr (vCode a E val : ChoraTerm) :
    noTr (mkVarEvalF vCode a E val) = true := by
  simp [mkVarEvalF, orF, andF, existsF, noTr, zeroF_noTr, stdNatF_noTr,
    succF_noTr, objLookupF_noTr]

theorem mkVarEvalF_len_le (vCode a E val : ChoraTerm) :
    (mkVarEvalF vCode a E val).len ≤
      2000000 * ((encodeChoraTerm vCode).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length +
        (encodeChoraTerm val).length) + 300000000 := by
  have hzv := zeroF_len_le vCode
  have heq := eqF_len val a
  have hstd := stdNatF_len_le (var 0)
  have hsucc := succF_len_le (var 0) (liftTerm 1 vCode)
  have hobj := objLookupF_len_le (liftTerm 1 E) (var 0) (liftTerm 1 val)
  have hvl := liftTerm_len_le 1 vCode
  have hEl := liftTerm_len_le 1 E
  have hvall := liftTerm_len_le 1 val
  have hv0 := var_len 0
  simp only [mkVarEvalF, orF_len, andF_len, existsF_len]
  omega

/-- Object-language class-membership atom. -/
def mkClsMemAtomF (uCode cIdx a E val : ChoraTerm) : ChoraFormula :=
  andF (mkVarEvalF uCode a E val) (clsLookupF E cIdx val)

theorem mkClsMemAtomF_wellScoped {dep : ℕ} {uCode cIdx a E val : ChoraTerm}
    (hu : WellScopedChoraTerm dep uCode = true)
    (hc : WellScopedChoraTerm dep cIdx = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hE : WellScopedChoraTerm dep E = true)
    (hval : WellScopedChoraTerm dep val = true) :
    WellScopedChora dep 0 (mkClsMemAtomF uCode cIdx a E val) = true := by
  unfold mkClsMemAtomF
  exact andF_wellScoped
    (mkVarEvalF_wellScoped hu ha hE hval)
    (clsLookupF_wellScoped hE hc hval)

theorem mkClsMemAtomF_noTr (uCode cIdx a E val : ChoraTerm) :
    noTr (mkClsMemAtomF uCode cIdx a E val) = true := by
  simp [mkClsMemAtomF, andF, noTr, mkVarEvalF_noTr, clsLookupF_noTr]

theorem mkClsMemAtomF_len_le (uCode cIdx a E val : ChoraTerm) :
    (mkClsMemAtomF uCode cIdx a E val).len ≤
      2000000 * ((encodeChoraTerm uCode).length + (encodeChoraTerm a).length) +
        3000000 * ((encodeChoraTerm E).length + (encodeChoraTerm val).length) +
        1000000 * (encodeChoraTerm cIdx).length + 500000000 := by
  have hvar := mkVarEvalF_len_le uCode a E val
  have hcls := clsLookupF_len_le E cIdx val
  simp only [mkClsMemAtomF, andF_len]
  omega

theorem sdVarOfNat_wellScoped {d v : ℕ} (hv : v ≤ d) :
    sdWellScopedVar d (sdVarOfNat v) = true := by
  cases v with
  | zero => rfl
  | succ v =>
      simp only [sdVarOfNat, sdWellScopedVar, decide_eq_true_eq]
      rw [SDIdx.toNat_ofNat]
      omega

/-- Exact evaluation of the MK set-variable decoder. -/
theorem mkVarEvalF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {dep : ℕ} (vCode a E val : ChoraTerm)
    (hv : WellScopedChoraTerm dep vCode = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hE : WellScopedChoraTerm dep E = true)
    (hval : WellScopedChoraTerm dep val = true)
    (h : WellScopedChora dep 0 (mkVarEvalF vCode a E val) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (vv : ℕ) (av valv : M.Carrier) (Ev : HigherObj M.Carrier)
    (hvv : ChoraEvalTerm M vCode hv x env = baseObj M (M.natEmbed vv))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev)
    (hvalv : ChoraEvalTerm M val hval x env = baseObj M valv) :
    ChoraEvalWith M trPred (mkVarEvalF vCode a E val) h x env cEnv ↔
      MkVarEvalSem M vv av Ev valv := by
  unfold mkVarEvalF at h
  let inner : ChoraFormula :=
    andF (stdNatF (var 0))
      (andF (succF (var 0) (liftTerm 1 vCode))
        (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))
  let left : ChoraFormula := andF (zeroF vCode) (.e val a)
  let right : ChoraFormula := existsF inner
  have hleft : WellScopedChora dep 0 left = true := by
    dsimp only [left]
    apply andF_wellScoped
    · exact zeroF_wellScoped hv
    · simpa [WellScopedChora] using And.intro hval ha
  have hbody : WellScopedChora (dep + 1) 0 inner = true := by
    dsimp only [inner]
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hv)
    · exact objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
        (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hval)
  have hright : WellScopedChora dep 0 right = true := by
    dsimp only [right]
    exact existsF_wellScoped hbody
  have h' : WellScopedChora dep 0 (orF left right) = true := by
    dsimp only [orF]
    exact orF_wellScoped hleft hright
  have hEq : orF left right = mkVarEvalF vCode a E val := rfl
  rw [hEq] at h'
  rw [choraEvalWith_proof_irrel M trPred (mkVarEvalF vCode a E val) h h'
    x env cEnv]
  change (ChoraEvalWith M trPred (orF left right) h' x env cEnv) ↔ _
  rw [orF_eval_canon M trPred left right h' hleft hright x env cEnv]
  constructor
  · rintro (hl | hr)
    · dsimp only [left] at hl
      rw [andF_eval_canon M trPred (zeroF vCode) (.e val a) hleft
        (zeroF_wellScoped hv)
        (by simpa [WellScopedChora] using And.intro hval ha) x env cEnv] at hl
      have hz := (zeroF_eval M trPred vCode (zeroF_wellScoped hv) hv
        x env cEnv).1 hl.1
      have hzv : vv = 0 :=
        M.natEmbed_inj (baseObj_injective M (hvv.symm.trans hz))
      have hw : WellScopedChora dep 0 (.e val a) = true := by
        simpa [WellScopedChora] using And.intro hval ha
      have he : ChoraEvalWith M trPred (.e val a) hw x env cEnv := hl.2
      change ChoraEvalTerm M val hval x env =
        ChoraEvalTerm M a ha x env at he
      have he' : valv = av :=
        baseObj_injective M (hvalv.symm.trans (he.trans hav))
      exact Or.inl ⟨hzv, he'⟩
    · dsimp only [right] at hr
      rw [existsF_eval_canon M trPred inner hright hbody
        x env cEnv] at hr
      rcases hr with ⟨yObj, hy⟩
      let env1 : Fin (dep + 1) → HigherObj M.Carrier := choraPushEnv yObj env
      dsimp only [inner] at hy
      rw [andF_eval_canon M trPred (stdNatF (var 0))
        (andF (succF (var 0) (liftTerm 1 vCode))
          (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))
        hbody (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega)))
        (andF_wellScoped
          (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
            (wellScoped_liftTerm 1 hv))
          (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
            (wellScoped_var (d := dep + 1) (by omega))
            (wellScoped_liftTerm 1 hval)))
        x env1 cEnv] at hy
      have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
        wellScoped_var (d := dep + 1) (by omega)
      have hstd := (stdNatF_eval M trPred (var 0)
        (stdNatF_wellScoped hv0) hv0 x env1 cEnv).1 hy.1
      rcases hstd with ⟨k, hk⟩
      have hyk : yObj = baseObj M (M.natEmbed k) := by
        rw [← choraEvalTerm_var_zero M yObj x env hv0]
        exact hk
      have hrestW : WellScopedChora (dep + 1) 0
          (andF (succF (var 0) (liftTerm 1 vCode))
            (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val))) = true :=
        andF_wellScoped
          (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv))
          (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
            (wellScoped_liftTerm 1 hval))
      have hrestEval := hy.2
      rw [andF_eval_canon M trPred
        (succF (var 0) (liftTerm 1 vCode))
        (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val))
        hrestW
        (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv))
        (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
          (wellScoped_liftTerm 1 hval)) x env1 cEnv] at hrestEval
      have hsucc := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 vCode)
        (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv)) hv0
        (wellScoped_liftTerm 1 hv) x env1 cEnv k ?_).1 hrestEval.1
      · have hlv := hsucc
        rw [choraEvalTerm_liftTerm_succ M 0 vCode yObj x env _] at hlv
        rw [choraEvalTerm_liftTerm_zero_auto M vCode _ x env] at hlv
        have hve : vv = k + 1 := by
          exact M.natEmbed_inj (baseObj_injective M
            (hvv.symm.trans hlv))
        have hObjRaw := (objLookupF_eval M trPred (liftTerm 1 E) (var 0)
          (liftTerm 1 val) (wellScoped_liftTerm 1 hE) hv0
          (wellScoped_liftTerm 1 hval)
          (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
            (wellScoped_liftTerm 1 hval)) x env1 cEnv).1 hrestEval.2
        rcases hObjRaw with ⟨kv, yv, hkv, hyv, hsem⟩
        have hkvk : kv = k :=
          M.natEmbed_inj (baseObj_injective M (hkv.symm.trans hk))
        have hyvv : yv = valv := by
          -- Both sides evaluate lifted `val`; compare with `hvalv`.
          rw [choraEvalTerm_liftTerm_succ M 0 val yObj x env _] at hyv
          rw [choraEvalTerm_liftTerm_zero_auto M val _ x env] at hyv
          exact baseObj_injective M (hyv.symm.trans hvalv)
        have hEvE : ChoraEvalTerm M (liftTerm 1 E)
            (wellScoped_liftTerm 1 hE) x env1 = Ev := by
          rw [choraEvalTerm_liftTerm_succ M 0 E yObj x env _]
          rw [choraEvalTerm_liftTerm_zero_auto M E _ x env]
          exact hEv
        refine Or.inr ⟨k, ?_, ?_⟩
        · exact hve
        · have hsem' := hsem
          rw [hEvE, hkvk, hyvv] at hsem'
          exact hsem'
      · rw [← hyk]
        exact choraEvalTerm_var_zero M yObj x env hv0
  · rintro (⟨hvv0, hvalvav⟩ | ⟨n, hveq, hlook⟩)
    · left
      refine (andF_eval_canon M trPred (zeroF vCode) (.e val a) hleft
        (zeroF_wellScoped hv)
        (by simpa [WellScopedChora] using And.intro hval ha)
        x env cEnv).2 ⟨?_, ?_⟩
      · apply (zeroF_eval M trPred vCode (zeroF_wellScoped hv) hv
          x env cEnv).2
        rw [hvv, hvv0]
      · show ChoraEvalWith M trPred (.e val a)
          (by simpa [WellScopedChora] using And.intro hval ha) x env cEnv
        change ChoraEvalTerm M val hval x env =
          ChoraEvalTerm M a ha x env
        rw [hvalv, hav, hvalvav]
    · right
      let yObj : HigherObj M.Carrier := baseObj M (M.natEmbed n)
      let env1 : Fin (dep + 1) → HigherObj M.Carrier := choraPushEnv yObj env
      have hyk : ChoraEvalTerm M (var 0) (wellScoped_var (d := dep + 1) (by omega))
          x env1 = baseObj M (M.natEmbed n) :=
        choraEvalTerm_var_zero M yObj x env _
      have hstd := (stdNatF_eval M trPred (var 0)
        (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega)))
        (wellScoped_var (d := dep + 1) (by omega)) x env1 cEnv).2 ⟨n, hyk⟩
      have hsuccLift : ChoraEvalTerm M (liftTerm 1 vCode)
          (wellScoped_liftTerm 1 hv) x env1 = baseObj M (M.natEmbed (n + 1)) := by
        rw [choraEvalTerm_liftTerm_succ M 0 vCode yObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto M vCode _ x env]
        rw [hvv, hveq]
      have hsucc := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 vCode)
        (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
          (wellScoped_liftTerm 1 hv))
        (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hv) x env1 cEnv n hyk).2 hsuccLift
      have hvalLift : ChoraEvalTerm M (liftTerm 1 val)
          (wellScoped_liftTerm 1 hval) x env1 = baseObj M valv := by
        rw [choraEvalTerm_liftTerm_succ M 0 val yObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto M val _ x env]
        exact hvalv
      have hELift : ChoraEvalTerm M (liftTerm 1 E)
          (wellScoped_liftTerm 1 hE) x env1 = Ev := by
        rw [choraEvalTerm_liftTerm_succ M 0 E yObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto M E _ x env]
        exact hEv
      have hobj := (objLookupF_eval M trPred (liftTerm 1 E) (var 0)
        (liftTerm 1 val) (wellScoped_liftTerm 1 hE)
        (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hval)
        (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
          (wellScoped_var (d := dep + 1) (by omega))
          (wellScoped_liftTerm 1 hval)) x env1 cEnv).2
      have hbodyE : ChoraEvalWith M trPred inner hbody x env1 cEnv := by
        dsimp only [inner]
        apply (andF_eval_canon M trPred (stdNatF (var 0))
          (andF (succF (var 0) (liftTerm 1 vCode))
            (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))
          hbody (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega)))
          (andF_wellScoped
            (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
              (wellScoped_liftTerm 1 hv))
            (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
              (wellScoped_var (d := dep + 1) (by omega))
              (wellScoped_liftTerm 1 hval))) x env1 cEnv).2
        refine ⟨hstd, ?_⟩
        apply (andF_eval_canon M trPred
          (succF (var 0) (liftTerm 1 vCode))
          (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val))
          (andF_wellScoped
            (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
              (wellScoped_liftTerm 1 hv))
            (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
              (wellScoped_var (d := dep + 1) (by omega))
              (wellScoped_liftTerm 1 hval)))
          (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
            (wellScoped_liftTerm 1 hv))
          (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
            (wellScoped_var (d := dep + 1) (by omega))
            (wellScoped_liftTerm 1 hval)) x env1 cEnv).2
        refine ⟨hsucc, ?_⟩
        apply hobj
        refine ⟨n, valv, hyk, hvalLift, ?_⟩
        rw [hELift]
        simpa using hlook
      exact (existsF_eval_canon M trPred inner hright hbody
        x env cEnv).2 ⟨yObj, hbodyE⟩

/-- Two environment pushes do not change the value of a term lifted by two. -/
theorem choraEvalTerm_liftTerm_two (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (y₁ y₂ a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (hl : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true) :
    ChoraEvalTerm M (liftTerm 2 t) hl a
        (choraPushEnv y₂ (choraPushEnv y₁ env)) =
      ChoraEvalTerm M t ht a env := by
  rw [choraEvalTerm_liftTerm_succ M 1 t y₂ a (choraPushEnv y₁ env) hl]
  rw [choraEvalTerm_liftTerm_succ M 0 t y₁ a env _]
  exact choraEvalTerm_liftTerm_zero_auto M t _ a env
