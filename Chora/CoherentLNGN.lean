/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDef
public import Chora.KuratowskiEnv
public import Chora.ReferenceLNGN

/-!
# Coherent LNGN models and object-language CNF embeddings

`CoherentLNGNModel` records the zero-large-cardinal compatibility interface:
the CNF embedding is a transitive set, local truncations agree inside the
carrier of their initial segment and are zero outside it.  We then define the
graph formula `cnfEmbedF`, the carrier formula `univCarrierAtF`, and the
parameterized truncation formula `truncOpAtF`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

/-- The compatibility interface between an LNGN-admissible model and its CNF embedding. -/
structure CoherentLNGNModel (M : LNGNAdmissibleModel.{u}) : Prop where
  cnfEmbed_mem_iff : ∀ (α : CNFOrd) (x : M.Carrier),
    M.mem x (M.cnfEmbed α) ↔ ∃ β : CNFOrd, β < α ∧ x = M.cnfEmbed β
  cnfEmbed_uniq : ∀ (α : CNFOrd) (a : M.Carrier),
    (∀ x : M.Carrier, M.mem x a ↔ ∃ β : CNFOrd, β < α ∧ x = M.cnfEmbed β) →
    a = M.cnfEmbed α
  univFnAt_in : ∀ (α : CNFOrd) (x : M.Carrier),
    M.mem x (univCarrier M α) → M.mem (M.univFn x) (univCarrier M α) →
    M.univFnAt α x = M.univFn x
  univFnAt_out : ∀ (α : CNFOrd) (x : M.Carrier),
    M.mem x (univCarrier M α) → ¬ M.mem (M.univFn x) (univCarrier M α) →
    M.univFnAt α x = M.natEmbed 0
  thetaFnAt_in : ∀ (α : CNFOrd) (x : M.Carrier),
    M.mem x (univCarrier M α) → M.mem (M.thetaFn x) (univCarrier M α) →
    M.thetaFnAt α x = M.thetaFn x
  thetaFnAt_out : ∀ (α : CNFOrd) (x : M.Carrier),
    M.mem x (univCarrier M α) → ¬ M.mem (M.thetaFn x) (univCarrier M α) →
    M.thetaFnAt α x = M.natEmbed 0

def cnfGraphTotalF (G : ChoraTerm) : ChoraFormula :=
  forallF (impF (stdNatF (var 0))
    (existsF (andF (baseF (var 0))
      (envLookupF (liftTerm 2 G) (var 1) (var 0)))))

def cnfGraphExtF (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1)) (andF (baseF (var 0))
      (envLookupF (liftTerm 2 G) (var 1) (var 0))))
    (forallF (impF (baseF (var 0))
      (iffF (.m (var 0) (var 1))
        (existsF (andF (stdNatF (var 0))
          (andF (cnfLtF (var 0) (var 3))
            (envLookupF (liftTerm 4 G) (var 0) (var 1))))))))))

/-- The graph of the CNF embedding is a closed initial-segment graph. -/
def cnfGraphClosedF (G : ChoraTerm) : ChoraFormula :=
  andF (cnfGraphTotalF G) (cnfGraphExtF G)

/-- `a` is the CNF embedding of `i`. -/
def cnfEmbedF (i a : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (baseF a)
    (existsF (andF (cnfGraphClosedF (var 0))
      (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a)))))

/-- `u` is the universe carrier at `i`. -/
def univCarrierAtF (i u : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (baseF u)
    (existsF (andF (cnfEmbedF (liftTerm 1 i) (var 0))
      (.u (var 0) (liftTerm 1 u)))))

/-- Apply either the local universe function or the local theta function. -/
def truncApplyF (useTheta : Bool) (x w : ChoraTerm) : ChoraFormula :=
  if useTheta then .h x w else .u x w

def truncWitnessF (useTheta : Bool) (u x y : ChoraTerm) : ChoraFormula :=
  existsF (andF (baseF (var 0))
    (andF (truncApplyF useTheta (liftTerm 1 x) (var 0))
      (orF (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0)))
        (andF (notF (.m (var 0) (liftTerm 1 u)))
          (zeroF (liftTerm 1 y))))))

/-- Parameterized local truncation of one element of the universe carrier. -/
def truncOpAtF (useTheta : Bool) (u x y : ChoraTerm) : ChoraFormula :=
  andF (baseF u) (andF (baseF x) (andF (baseF y)
    (andF (.m x u) (truncWitnessF useTheta u x y))))

/-- Local universe truncation. -/
def univAtF (u x y : ChoraTerm) : ChoraFormula := truncOpAtF false u x y

/-- Local theta truncation. -/
def thetaAtF (u x y : ChoraTerm) : ChoraFormula := truncOpAtF true u x y

theorem cnfGraphTotalF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (cnfGraphTotalF G) = true := by
  unfold cnfGraphTotalF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))

theorem cnfGraphExtF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (cnfGraphExtF G) = true := by
  unfold cnfGraphExtF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  · apply forallF_wellScoped
    apply impF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 3) (by omega))
    · apply iffF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 3) (by omega))
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
      · apply existsF_wellScoped
        apply andF_wellScoped
        · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (by omega))
        apply andF_wellScoped
        · exact cnfLtF_wellScoped (wellScoped_var (d := d + 4) (by omega))
            (wellScoped_var (d := d + 4) (k := 3) (by omega))
        · exact envLookupF_wellScoped (wellScoped_liftTerm 4 hG)
            (wellScoped_var (d := d + 4) (by omega))
            (wellScoped_var (d := d + 4) (k := 1) (by omega))

theorem cnfGraphTotalF_noTr (G : ChoraTerm) :
    noTr (cnfGraphTotalF G) = true := by
  simp [cnfGraphTotalF, forallF, impF, existsF, andF, noTr, stdNatF_noTr,
    baseF_noTr, envLookupF_noTr]

theorem cnfGraphExtF_noTr (G : ChoraTerm) :
    noTr (cnfGraphExtF G) = true := by
  simp [cnfGraphExtF, forallF, impF, iffF, andF, existsF, notF, noTr,
    stdNatF_noTr, baseF_noTr, envLookupF_noTr, cnfLtF_noTr]

theorem cnfGraphTotalF_len_le (G : ChoraTerm) :
    (cnfGraphTotalF G).len ≤ 400000 * (encodeChoraTerm G).length + 40000000 := by
  have he := envLookupF_len_le (liftTerm 2 G) (var 1) (var 0)
  have hlg := liftTerm_len_le 2 G
  have h0 := var_len 0; have h1 := var_len 1
  have hs := stdNatF_len_le (var 0)
  have hb := baseF_len_le (var 0)
  simp only [cnfGraphTotalF, forallF_len, impF_len, existsF_len, andF_len]
  omega

theorem cnfGraphExtF_len_le (G : ChoraTerm) :
    (cnfGraphExtF G).len ≤ 110000000000 + 2000000 * (encodeChoraTerm G).length := by
  have he1 := envLookupF_len_le (liftTerm 2 G) (var 1) (var 0)
  have he2 := envLookupF_len_le (liftTerm 4 G) (var 0) (var 1)
  have hlt := cnfLtF_len_le (var 0) (var 3)
  have hlg2 := liftTerm_len_le 2 G
  have hlg4 := liftTerm_len_le 4 G
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3
  have hs0 := stdNatF_len_le (var 0)
  have hs1 := stdNatF_len_le (var 1)
  have hb := baseF_len_le (var 0)
  have hm := memF_len (var 0) (var 1)
  simp only [cnfGraphExtF, forallF_len, impF_len, iffF_len, andF_len, existsF_len, hm]
  omega

theorem cnfGraphClosedF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (cnfGraphClosedF G) = true := by
  unfold cnfGraphClosedF
  apply andF_wellScoped
  · exact cnfGraphTotalF_wellScoped hG
  · exact cnfGraphExtF_wellScoped hG

theorem cnfGraphClosedF_noTr (G : ChoraTerm) :
    noTr (cnfGraphClosedF G) = true := by
  simp [cnfGraphClosedF, andF, noTr, cnfGraphTotalF_noTr, cnfGraphExtF_noTr]

theorem cnfGraphClosedF_len_le (G : ChoraTerm) :
    (cnfGraphClosedF G).len ≤ 112000000000 + 3000000 * (encodeChoraTerm G).length := by
  have h1 := cnfGraphTotalF_len_le G
  have h2 := cnfGraphExtF_len_le G
  simp only [cnfGraphClosedF, andF_len]
  omega

theorem cnfEmbedF_wellScoped {d : ℕ} {i a : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (ha : WellScopedChoraTerm d a = true) :
    WellScopedChora d 0 (cnfEmbedF i a) = true := by
  unfold cnfEmbedF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact cnfGraphClosedF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact envLookupF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 ha)

theorem cnfEmbedF_noTr (i a : ChoraTerm) : noTr (cnfEmbedF i a) = true := by
  simp [cnfEmbedF, andF, existsF, noTr, stdNatF_noTr, baseF_noTr,
    cnfGraphClosedF_noTr, envLookupF_noTr]

theorem cnfEmbedF_len_le (i a : ChoraTerm) :
    (cnfEmbedF i a).len ≤
      113000000000 + 1000000 * ((encodeChoraTerm i).length + (encodeChoraTerm a).length) := by
  have hg := cnfGraphClosedF_len_le (var 0)
  have he := envLookupF_len_le (var 0) (liftTerm 1 i) (liftTerm 1 a)
  have hli := liftTerm_len_le 1 i
  have hla := liftTerm_len_le 1 a
  have h0 := var_len 0
  have hs := stdNatF_len_le i
  have hb := baseF_len_le a
  simp only [cnfEmbedF, andF_len, existsF_len]
  omega

private theorem univAtom_len (t u : ChoraTerm) :
    (ChoraFormula.u t u).len =
      (encodeChoraTerm t).length + (encodeChoraTerm u).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode]

theorem univCarrierAtF_wellScoped {d : ℕ} {i u : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (univCarrierAtF i u) = true := by
  unfold univCarrierAtF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact baseF_wellScoped hu
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact cnfEmbedF_wellScoped (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := d + 1) (by omega))
  · simp [WellScopedChora, wellScoped_var (d := d + 1) (k := 0) (by omega),
      wellScoped_liftTerm 1 hu]

theorem univCarrierAtF_noTr (i u : ChoraTerm) :
    noTr (univCarrierAtF i u) = true := by
  simp [univCarrierAtF, andF, existsF, noTr, stdNatF_noTr, baseF_noTr,
    cnfEmbedF_noTr]

theorem univCarrierAtF_len_le (i u : ChoraTerm) :
    (univCarrierAtF i u).len ≤
      114000000000 + 2000000 * ((encodeChoraTerm i).length + (encodeChoraTerm u).length) := by
  have hc := cnfEmbedF_len_le (liftTerm 1 i) (var 0)
  have hli := liftTerm_len_le 1 i
  have h0 := var_len 0
  have hs := stdNatF_len_le i
  have hb := baseF_len_le u
  have hm := univAtom_len (var 0) (liftTerm 1 u)
  have hlu := liftTerm_len_le 1 u
  simp only [univCarrierAtF, andF_len, existsF_len, hm]
  omega

private theorem truncApplyF_wellScoped {d : ℕ} (useTheta : Bool) {x w : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true) (hw : WellScopedChoraTerm d w = true) :
    WellScopedChora d 0 (truncApplyF useTheta x w) = true := by
  cases useTheta <;> simp [truncApplyF, WellScopedChora, hx, hw]

private theorem truncApplyF_noTr (useTheta : Bool) (x w : ChoraTerm) :
    noTr (truncApplyF useTheta x w) = true := by
  cases useTheta <;> simp [truncApplyF, noTr]

private theorem truncApplyF_len_le (useTheta : Bool) (x w : ChoraTerm) :
    (truncApplyF useTheta x w).len ≤
      (encodeChoraTerm x).length + (encodeChoraTerm w).length + 1 := by
  cases useTheta <;> simp [truncApplyF, ChoraFormula.len, ChoraFormula.encode]

private theorem truncWitnessF_wellScoped {d : ℕ} (useTheta : Bool)
    {u x y : ChoraTerm} (hu : WellScopedChoraTerm d u = true)
    (hx : WellScopedChoraTerm d x = true) (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (truncWitnessF useTheta u x y) = true := by
  unfold truncWitnessF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact truncApplyF_wellScoped useTheta (wellScoped_liftTerm 1 hx)
      (wellScoped_var (d := d + 1) (by omega))
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hu)
    · exact eqF_wellScoped (wellScoped_liftTerm 1 hy)
        (wellScoped_var (d := d + 1) (by omega))
  · apply andF_wellScoped
    · exact notF_wellScoped (memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hu))
    · exact zeroF_wellScoped (wellScoped_liftTerm 1 hy)

private theorem truncWitnessF_noTr (useTheta : Bool) (u x y : ChoraTerm) :
    noTr (truncWitnessF useTheta u x y) = true := by
  cases useTheta <;>
    simp [truncWitnessF, andF, orF, existsF, notF, noTr, baseF_noTr,
      truncApplyF, zeroF_noTr]

private theorem truncWitnessF_len_le (useTheta : Bool) (u x y : ChoraTerm) :
    (truncWitnessF useTheta u x y).len ≤
      1000000 * ((encodeChoraTerm u).length + (encodeChoraTerm x).length +
        (encodeChoraTerm y).length) + 1000000 := by
  have ha := truncApplyF_len_le useTheta (liftTerm 1 x) (var 0)
  have hlu := liftTerm_len_le 1 u
  have hlx := liftTerm_len_le 1 x
  have hly := liftTerm_len_le 1 y
  have h0 := var_len 0
  have hb := baseF_len_le (var 0)
  have hm := memF_len (var 0) (liftTerm 1 u)
  have he := eqF_len (liftTerm 1 y) (var 0)
  have hz := zeroF_len_le (liftTerm 1 y)
  simp only [truncWitnessF, existsF_len, andF_len, orF_len, notF_len, hm, he]
  omega

theorem truncOpAtF_wellScoped {d : ℕ} (useTheta : Bool) {u x y : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (truncOpAtF useTheta u x y) = true := by
  unfold truncOpAtF
  apply andF_wellScoped
  · exact baseF_wellScoped hu
  apply andF_wellScoped
  · exact baseF_wellScoped hx
  apply andF_wellScoped
  · exact baseF_wellScoped hy
  apply andF_wellScoped
  · exact memF_wellScoped hx hu
  · exact truncWitnessF_wellScoped useTheta hu hx hy

theorem truncOpAtF_noTr (useTheta : Bool) (u x y : ChoraTerm) :
    noTr (truncOpAtF useTheta u x y) = true := by
  simp [truncOpAtF, andF, noTr, baseF_noTr, truncWitnessF_noTr]

theorem truncOpAtF_len_le (useTheta : Bool) (u x y : ChoraTerm) :
    (truncOpAtF useTheta u x y).len ≤
      2000000 * ((encodeChoraTerm u).length + (encodeChoraTerm x).length +
        (encodeChoraTerm y).length) + 2000000 := by
  have hb1 := baseF_len_le u
  have hb2 := baseF_len_le x
  have hb3 := baseF_len_le y
  have hm := memF_len x u
  have hw := truncWitnessF_len_le useTheta u x y
  simp only [truncOpAtF, andF_len]
  omega

theorem univAtF_wellScoped {d : ℕ} {u x y : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (univAtF u x y) = true :=
  truncOpAtF_wellScoped false hu hx hy

theorem thetaAtF_wellScoped {d : ℕ} {u x y : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (thetaAtF u x y) = true :=
  truncOpAtF_wellScoped true hu hx hy

theorem univAtF_noTr (u x y : ChoraTerm) : noTr (univAtF u x y) = true :=
  truncOpAtF_noTr false u x y

theorem thetaAtF_noTr (u x y : ChoraTerm) : noTr (thetaAtF u x y) = true :=
  truncOpAtF_noTr true u x y

theorem univAtF_len_le (u x y : ChoraTerm) :
    (univAtF u x y).len ≤
      2000000 * ((encodeChoraTerm u).length + (encodeChoraTerm x).length +
        (encodeChoraTerm y).length) + 2000000 :=
  truncOpAtF_len_le false u x y

theorem thetaAtF_len_le (u x y : ChoraTerm) :
    (thetaAtF u x y).len ≤
      2000000 * ((encodeChoraTerm u).length + (encodeChoraTerm x).length +
        (encodeChoraTerm y).length) + 2000000 :=
  truncOpAtF_len_le true u x y

theorem cnfGraphTotalF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (cnfGraphTotalF G) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cnfGraphTotalF G) h pt env cEnv ↔
      ∀ j : ℕ, ∃ y : M.Carrier,
        EnvLookupSem M (ChoraEvalTerm M G hG pt env) j y := by
  let body : ChoraFormula := impF (stdNatF (var 0))
    (existsF (andF (baseF (var 0))
      (envLookupF (liftTerm 2 G) (var 1) (var 0))))
  have h' : WellScopedChora d 0 (forallF body) = true := by
    simpa only [cnfGraphTotalF, body] using h
  have hbody : WellScopedChora (d + 1) 0 body = true := h'
  have h0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hStdScope : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped h0_1
  have h0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have h1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hG2 : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  have hExScope : WellScopedChora (d + 1) 0
      (existsF (andF (baseF (var 0))
        (envLookupF (liftTerm 2 G) (var 1) (var 0)))) = true := by
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact baseF_wellScoped h0_2
    · exact envLookupF_wellScoped hG2 h0_2 h1_2
  have hAndScope := wf_existsF_body hExScope
  have hBaseScope := wf_andF_left hAndScope
  have hEnvScope := wf_andF_right hAndScope
  rw [choraEvalWith_proof_irrel M trPred (cnfGraphTotalF G) h h' pt env cEnv]
  change ChoraEvalWith M trPred (forallF body) h' pt env cEnv ↔ _
  rw [forallF_eval_canon2 M trPred body h' hbody]
  simp only [body, impF_eval_canon M trPred (stdNatF (var 0))
    (existsF (andF (baseF (var 0))
      (envLookupF (liftTerm 2 G) (var 1) (var 0)))) hbody hStdScope hExScope]
  simp only [existsF_eval_canon M trPred
    (andF (baseF (var 0)) (envLookupF (liftTerm 2 G) (var 1) (var 0)))
    hExScope hAndScope]
  simp only [andF_eval_canon M trPred (baseF (var 0))
    (envLookupF (liftTerm 2 G) (var 1) (var 0)) hAndScope hBaseScope hEnvScope]
  simp only [stdNatF_eval M trPred (var 0) hStdScope h0_1]
  simp only [baseF_eval M trPred (var 0) hBaseScope h0_2]
  simp only [envLookupF_eval M trPred (liftTerm 2 G) (var 1) (var 0) hG2 h1_2 h0_2]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d G _ hG]
  constructor
  · intro H j
    rcases H (baseObj M (M.natEmbed j)) ⟨j, rfl⟩ with
      ⟨y1, hy1f, kv, yv, hyj, hy1v, hsem⟩
    have hkv : j = kv := M.natEmbed_inj (baseObj_injective M hyj)
    subst kv
    exact ⟨yv, hsem⟩
  · intro H y hy
    rcases hy with ⟨j, rfl⟩
    rcases H j with ⟨yv, hsem⟩
    exact ⟨baseObj M yv, rfl, j, yv, rfl, rfl, hsem⟩

private theorem iffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h pt env cEnv ↔
      (ChoraEvalWith M trPred φ hφ pt env cEnv ↔
        ChoraEvalWith M trPred ψ hψ pt env cEnv) := by
  rw [iffF_eval M trPred]

theorem cnfGraphExtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (cnfGraphExtF G) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cnfGraphExtF G) h pt env cEnv ↔
      ∀ j : ℕ, ∀ y : M.Carrier,
        EnvLookupSem M (ChoraEvalTerm M G hG pt env) j y →
        ∀ x : M.Carrier, M.mem x y ↔
          ∃ k : ℕ, cnfOfNat k < cnfOfNat j ∧
            EnvLookupSem M (ChoraEvalTerm M G hG pt env) k x := by
  let E : ChoraFormula := existsF (andF (stdNatF (var 0))
    (andF (cnfLtF (var 0) (var 3))
      (envLookupF (liftTerm 4 G) (var 0) (var 1))))
  let B : ChoraFormula := forallF (impF (baseF (var 0))
    (iffF (.m (var 0) (var 1)) E))
  let A : ChoraFormula := andF (stdNatF (var 1))
    (andF (baseF (var 0)) (envLookupF (liftTerm 2 G) (var 1) (var 0)))
  have h' : WellScopedChora d 0 (forallF (forallF (impF A B))) = true := by
    simpa only [cnfGraphExtF, A, B, E] using h
  have hinner1 : WellScopedChora (d + 1) 0 (forallF (impF A B)) = true :=
    wf_forallF_body h'
  have hImp : WellScopedChora (d + 2) 0 (impF A B) = true :=
    wf_forallF_body hinner1
  have hA := wf_impF_left hImp
  have hB := wf_impF_right hImp
  have hStdJ := wf_andF_left hA
  have hArest := wf_andF_right hA
  have hBaseY := wf_andF_left hArest
  have hEnvY := wf_andF_right hArest
  have hImpX := wf_forallF_body hB
  have hBaseX := wf_impF_left hImpX
  have hIff := wf_impF_right hImpX
  have ht0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have ht1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have ht0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have ht1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have ht0_4 : WellScopedChoraTerm (d + 4) (var 0) = true :=
    wellScoped_var (d := d + 4) (by omega)
  have ht1_4 : WellScopedChoraTerm (d + 4) (var 1) = true :=
    wellScoped_var (d := d + 4) (by omega)
  have ht3_4 : WellScopedChoraTerm (d + 4) (var 3) = true :=
    wellScoped_var (d := d + 4) (by omega)
  have hG2 : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  have hG4 : WellScopedChoraTerm (d + 4) (liftTerm 4 G) = true :=
    wellScoped_liftTerm 4 hG
  have hMemX : WellScopedChora (d + 3) 0 (.m (var 0) (var 1)) = true :=
    memF_wellScoped ht0_3 ht1_3
  have hEAnd : WellScopedChora (d + 4) 0
      (andF (stdNatF (var 0)) (andF (cnfLtF (var 0) (var 3))
        (envLookupF (liftTerm 4 G) (var 0) (var 1)))) = true := by
    apply andF_wellScoped
    · exact stdNatF_wellScoped ht0_4
    apply andF_wellScoped
    · exact cnfLtF_wellScoped ht0_4 ht3_4
    · exact envLookupF_wellScoped hG4 ht0_4 ht1_4
  have hEScope : WellScopedChora (d + 3) 0 E = true := by
    change WellScopedChora (d + 3) 0 (existsF (andF (stdNatF (var 0))
      (andF (cnfLtF (var 0) (var 3))
        (envLookupF (liftTerm 4 G) (var 0) (var 1))))) = true
    exact existsF_wellScoped hEAnd
  have hEStd := wf_andF_left hEAnd
  have hErest := wf_andF_right hEAnd
  have hELt := wf_andF_left hErest
  have hEEnv := wf_andF_right hErest
  rw [choraEvalWith_proof_irrel M trPred (cnfGraphExtF G) h h' pt env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF (impF A B))) h' pt env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (impF A B)) h' hinner1]
  simp only [forallF_eval_canon2 M trPred (impF A B) hinner1 hImp]
  simp only [impF_eval_canon M trPred A B hImp hA hB]
  simp only [A, andF_eval_canon M trPred (stdNatF (var 1))
    (andF (baseF (var 0)) (envLookupF (liftTerm 2 G) (var 1) (var 0)))
    hA hStdJ hArest]
  simp only [andF_eval_canon M trPred (baseF (var 0))
    (envLookupF (liftTerm 2 G) (var 1) (var 0)) hArest hBaseY hEnvY]
  simp only [B, forallF_eval_canon2 M trPred
    (impF (baseF (var 0)) (iffF (.m (var 0) (var 1)) E)) hB hImpX]
  simp only [impF_eval_canon M trPred (baseF (var 0))
    (iffF (.m (var 0) (var 1)) E) hImpX hBaseX hIff]
  simp only [iffF_eval_canon M trPred (.m (var 0) (var 1)) E hIff hMemX hEScope]
  simp only [E, existsF_eval_canon M trPred
    (andF (stdNatF (var 0)) (andF (cnfLtF (var 0) (var 3))
      (envLookupF (liftTerm 4 G) (var 0) (var 1)))) hEScope hEAnd]
  simp only [andF_eval_canon M trPred (stdNatF (var 0))
    (andF (cnfLtF (var 0) (var 3))
      (envLookupF (liftTerm 4 G) (var 0) (var 1))) hEAnd hEStd hErest]
  simp only [andF_eval_canon M trPred (cnfLtF (var 0) (var 3))
    (envLookupF (liftTerm 4 G) (var 0) (var 1)) hErest hELt hEEnv]
  simp only [stdNatF_eval M trPred (var 1) hStdJ ht1_2]
  simp only [baseF_eval M trPred (var 0) hBaseY ht0_2]
  simp only [envLookupF_eval M trPred (liftTerm 2 G) (var 1) (var 0) hG2 ht1_2 ht0_2]
  simp only [baseF_eval M trPred (var 0) hBaseX ht0_3]
  simp only [stdNatF_eval M trPred (var 0) hEStd ht0_4]
  simp only [cnfLtF_eval M trPred (var 0) (var 3) ht0_4 ht3_4 hELt]
  simp only [envLookupF_eval M trPred (liftTerm 4 G) (var 0) (var 1) hG4 ht0_4 ht1_4]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d G _ hG]
  constructor
  · intro H j y hlook x
    have hH := H (baseObj M (M.natEmbed j)) (baseObj M y)
      ⟨⟨j, rfl⟩, rfl, ⟨j, y, rfl, rfl, hlook⟩⟩
      (baseObj M x) rfl
    constructor
    · intro hmx
      have hright := hH.1 hmx
      rcases hright with ⟨y3, hstd3, hcnf, henv⟩
      rcases hstd3 with ⟨k, hk⟩
      rcases hcnf with ⟨iv, jv, hy3iv, hyj, hlt⟩
      rcases henv with ⟨kv, yv, hy3kv, hxyv, hlookx⟩
      have hiv : iv = k :=
        M.natEmbed_inj (baseObj_injective M (hy3iv.symm.trans hk))
      have hjv : j = jv :=
        M.natEmbed_inj (baseObj_injective M hyj)
      have hkv : kv = k :=
        M.natEmbed_inj (baseObj_injective M (hy3kv.symm.trans hk))
      have hyv : yv = x :=
        (baseObj_injective M hxyv).symm
      subst iv
      subst jv
      subst kv
      subst yv
      exact ⟨k, hlt, hlookx⟩
    · rintro ⟨k, hlt, hlookk⟩
      exact hH.2 ⟨baseObj M (M.natEmbed k), ⟨k, rfl⟩,
        ⟨k, j, rfl, rfl, hlt⟩, ⟨k, x, rfl, rfl, hlookk⟩⟩
  · intro H y y1 hante y2 hy2
    rcases hante with ⟨hstdy, hy1f, henvY⟩
    rcases hstdy with ⟨j, hj⟩
    rcases henvY with ⟨kv, yv, hykv, hy1v, hlook⟩
    have hkvj : kv = j :=
      M.natEmbed_inj (baseObj_injective M (hykv.symm.trans hj))
    subst kv
    subst hj
    subst hy1v
    rcases exists_baseObj_of_zero hy2 with ⟨x, hx⟩
    subst hx
    have hH := H j yv hlook x
    have hbig : (∃ y3 : HigherObj M.Carrier,
        (∃ k, y3 = baseObj M (M.natEmbed k)) ∧
        (∃ iv jv : ℕ, y3 = baseObj M (M.natEmbed iv) ∧
          baseObj M (M.natEmbed j) = baseObj M (M.natEmbed jv) ∧
          cnfOfNat iv < cnfOfNat jv) ∧
        (∃ kv : ℕ, ∃ yv' : M.Carrier,
          y3 = baseObj M (M.natEmbed kv) ∧
            baseObj M x = baseObj M yv' ∧
            EnvLookupSem M (ChoraEvalTerm M G hG pt env) kv yv')) ↔
        ∃ k : ℕ, cnfOfNat k < cnfOfNat j ∧
          EnvLookupSem M (ChoraEvalTerm M G hG pt env) k x := by
      constructor
      · rintro ⟨y3, ⟨k, hk⟩, ⟨iv, jv, hy3iv, hjv, hlt⟩, ⟨kv', yv', hy3kv, hxyv, hlook'⟩⟩
        have hiv : iv = k :=
          M.natEmbed_inj (baseObj_injective M (hy3iv.symm.trans hk))
        have hjv' : j = jv :=
          M.natEmbed_inj (baseObj_injective M hjv)
        have hkv' : kv' = k :=
          M.natEmbed_inj (baseObj_injective M (hy3kv.symm.trans hk))
        have hyv' : yv' = x :=
          (baseObj_injective M hxyv).symm
        subst iv
        subst jv
        subst kv'
        subst yv'
        exact ⟨k, hlt, hlook'⟩
      · rintro ⟨k, hlt, hlookk⟩
        exact ⟨baseObj M (M.natEmbed k), ⟨k, rfl⟩,
          ⟨k, j, rfl, rfl, hlt⟩, ⟨k, x, rfl, rfl, hlookk⟩⟩
    rw [hbig]
    exact hH

private def CnfGraphClosedSem (M : UniverseModel.{u}) (G : HigherObj M.Carrier) : Prop :=
  (∀ j : ℕ, ∃ y : M.Carrier, EnvLookupSem M G j y) ∧
  (∀ (j : ℕ) (y : M.Carrier), EnvLookupSem M G j y →
      ∀ x : M.Carrier, M.mem x y ↔
        ∃ k : ℕ, cnfOfNat k < cnfOfNat j ∧ EnvLookupSem M G k x)

private theorem cnfGraphClosedF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (cnfGraphClosedF G) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cnfGraphClosedF G) h pt env cEnv ↔
      CnfGraphClosedSem M (ChoraEvalTerm M G hG pt env) := by
  have hcan : WellScopedChora d 0
      (andF (cnfGraphTotalF G) (cnfGraphExtF G)) = true := by
    simpa only [cnfGraphClosedF] using h
  have hTot := wf_andF_left hcan
  have hExt := wf_andF_right hcan
  rw [choraEvalWith_proof_irrel M trPred (cnfGraphClosedF G) h hcan pt env cEnv]
  simp only [cnfGraphClosedF, andF_eval_canon M trPred (cnfGraphTotalF G)
    (cnfGraphExtF G) hcan hTot hExt pt env cEnv]
  rw [cnfGraphTotalF_eval M trPred G hG hTot pt env cEnv]
  rw [cnfGraphExtF_eval M trPred G hG hExt pt env cEnv]
  rfl

private def cnfEmbedGoodG (M : LNGNAdmissibleModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨2, fun P : Order1 M.Carrier 2 =>
    ∃ j : ℕ, P = kPair (M.natEmbed j) (M.cnfEmbed (cnfOfNat j))⟩⟩

private theorem mem_cnfEmbedGoodG (M : LNGNAdmissibleModel.{u})
    (p : HigherObj M.Carrier) :
    higherMem M.toUniverseModel p (cnfEmbedGoodG M) ↔
      ∃ j : ℕ, p = kPairObj M.toUniverseModel (M.natEmbed j)
        (M.cnfEmbed (cnfOfNat j)) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero =>
      simp [cnfEmbedGoodG, higherMem]
      intro j hj
      cases hj
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp with
      | zero =>
          cases kp with
          | zero =>
              simp [cnfEmbedGoodG, higherMem]
              intro j hj
              cases hj
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [cnfEmbedGoodG, higherMem]
                  constructor
                  · rintro ⟨j, hj⟩
                    exact ⟨j, congrArg (fun P => (⟨1, ⟨1, P⟩⟩ : HigherObj M.Carrier)) hj⟩
                  · rintro ⟨j, hj⟩
                    injection hj with _ hj
                    injection hj with _ hS
                    exact ⟨j, hS⟩
              | succ kp =>
                  simp [cnfEmbedGoodG, higherMem]
                  intro j hj
                  cases hj
      | succ mp =>
          simp [cnfEmbedGoodG, higherMem]
          intro j hj
          cases hj

private theorem envLookup_cnfEmbedGoodG (M : LNGNAdmissibleModel.{u})
    (j : ℕ) (y : M.Carrier) :
    EnvLookupSem M.toUniverseModel (cnfEmbedGoodG M) j y ↔
      y = M.cnfEmbed (cnfOfNat j) := by
  constructor
  · rintro ⟨p, hp, hpair⟩
    rcases (mem_cnfEmbedGoodG M p).1 hp with ⟨i, rfl⟩
    have huniq := isKPairSem_unique M.toUniverseModel
      (isKPairSem_kPairObj M.toUniverseModel (M.natEmbed i)
        (M.cnfEmbed (cnfOfNat i))) hpair
    have hij : i = j := M.natEmbed_inj huniq.1
    simpa [hij] using huniq.2.symm
  · intro hy
    subst hy
    refine ⟨kPairObj M.toUniverseModel (M.natEmbed j)
      (M.cnfEmbed (cnfOfNat j)), ?_, ?_⟩
    · exact (mem_cnfEmbedGoodG M _).2 ⟨j, rfl⟩
    · exact isKPairSem_kPairObj M.toUniverseModel (M.natEmbed j)
        (M.cnfEmbed (cnfOfNat j))

private theorem cnfEmbedGoodG_closed (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) :
    CnfGraphClosedSem M.toUniverseModel (cnfEmbedGoodG M) := by
  refine ⟨?_, ?_⟩
  · intro j
    exact ⟨M.cnfEmbed (cnfOfNat j), (envLookup_cnfEmbedGoodG M j _).2 rfl⟩
  · intro j y hy x
    rw [envLookup_cnfEmbedGoodG M j y] at hy
    subst hy
    rw [hM.cnfEmbed_mem_iff]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rcases cnfOfNat_surjective β with ⟨k, hk⟩
      refine ⟨k, ?_, ?_⟩
      · simpa [hk] using hβ
      · exact (envLookup_cnfEmbedGoodG M k (M.cnfEmbed β)).2 (by rw [hk])
    · rintro ⟨k, hk, hlook⟩
      rw [envLookup_cnfEmbedGoodG M k x] at hlook
      exact ⟨cnfOfNat k, hk, hlook⟩

private theorem lookup_cnfEmbed_of_closed (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) (G : HigherObj M.Carrier)
    (hG : CnfGraphClosedSem M.toUniverseModel G) :
    ∀ (α : CNFOrd), ∀ (j : ℕ) (y : M.Carrier),
      cnfOfNat j = α → EnvLookupSem M.toUniverseModel G j y →
      y = M.cnfEmbed α := by
  have H : ∀ α : CNFOrd, ∀ (j : ℕ) (y : M.Carrier),
      cnfOfNat j = α → EnvLookupSem M.toUniverseModel G j y →
      y = M.cnfEmbed α := by
    intro α
    refine cnf_wellFounded.induction (C := fun α => ∀ (j : ℕ) (y : M.Carrier),
      cnfOfNat j = α → EnvLookupSem M.toUniverseModel G j y →
      y = M.cnfEmbed α) α ?_
    intro α ih j y hj hlook
    apply hM.cnfEmbed_uniq α y
    intro x
    rw [hG.2 j y hlook x]
    constructor
    · rintro ⟨k, hlt, hlookx⟩
      have hklt : cnfOfNat k < α := by simpa [hj] using hlt
      exact ⟨cnfOfNat k, hklt, ih (cnfOfNat k) hklt k x rfl hlookx⟩
    · rintro ⟨β, hβ, hx⟩
      subst hx
      rcases cnfOfNat_surjective β with ⟨k, hk⟩
      have hklt : cnfOfNat k < α := by rw [hk]; exact hβ
      refine ⟨k, by rw [hj]; exact hklt, ?_⟩
      rcases hG.1 k with ⟨yk, hyk⟩
      have hykeq := ih (cnfOfNat k) hklt k yk rfl hyk
      have hykeq' : yk = M.cnfEmbed β := by simpa [hk] using hykeq
      simpa [hykeq'] using hyk
  exact H

theorem cnfEmbedF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i a : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (ha : WellScopedChoraTerm d a = true)
    (h : WellScopedChora d 0 (cnfEmbedF i a) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi pt env =
      baseObj M.toUniverseModel (M.natEmbed iv)) :
    ChoraEvalWith M.toUniverseModel trPred (cnfEmbedF i a) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel a ha pt env =
        baseObj M.toUniverseModel (M.cnfEmbed (cnfOfNat iv)) := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF i) (andF (baseF a)
        (existsF (andF (cnfGraphClosedF (var 0))
          (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a)))))) = true := by
    simpa only [cnfEmbedF] using h
  have hiScope := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hbaseScope := wf_andF_left hrest
  have hExScope := wf_andF_right hrest
  have hExBody := wf_existsF_body hExScope
  have hGC := wf_andF_left hExBody
  have hEnv := wf_andF_right hExBody
  have hvar0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hli1 : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hla1 : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  rw [choraEvalWith_proof_irrel M.toUniverseModel trPred (cnfEmbedF i a) h hcan pt env cEnv]
  change ChoraEvalWith M.toUniverseModel trPred
    (andF (stdNatF i) (andF (baseF a)
      (existsF (andF (cnfGraphClosedF (var 0))
        (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a)))))) hcan pt env cEnv ↔ _
  simp only [andF_eval_canon M.toUniverseModel trPred (stdNatF i)
    (andF (baseF a) (existsF (andF (cnfGraphClosedF (var 0))
      (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a)))))
    hcan hiScope hrest]
  simp only [andF_eval_canon M.toUniverseModel trPred (baseF a)
    (existsF (andF (cnfGraphClosedF (var 0))
      (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a))))
    hrest hbaseScope hExScope]
  simp only [existsF_eval_canon M.toUniverseModel trPred
    (andF (cnfGraphClosedF (var 0))
      (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a))) hExScope hExBody]
  simp only [andF_eval_canon M.toUniverseModel trPred (cnfGraphClosedF (var 0))
    (envLookupF (var 0) (liftTerm 1 i) (liftTerm 1 a)) hExBody hGC hEnv]
  simp only [stdNatF_eval M.toUniverseModel trPred i hiScope hi]
  simp only [baseF_eval M.toUniverseModel trPred a hbaseScope ha]
  simp only [cnfGraphClosedF_eval M.toUniverseModel trPred (var 0) hvar0_1 hGC]
  simp only [envLookupF_eval M.toUniverseModel trPred (var 0) (liftTerm 1 i)
    (liftTerm 1 a) hvar0_1 hli1 hla1]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi,
    choraEvalTerm_proof_irrel M.toUniverseModel d a _ ha]
  constructor
  · rintro ⟨⟨k, hk⟩, haf, G, hGsem, kv, yv, hikv, hayv, hlook⟩
    have hkv : iv = kv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hiv.symm.trans hikv))
    have hyv : yv = M.cnfEmbed (cnfOfNat iv) := by
      have h := lookup_cnfEmbed_of_closed M hM G hGsem (cnfOfNat kv) kv yv rfl hlook
      simpa [hkv] using h
    simp [hayv, hyv]
  · intro hva
    exact ⟨⟨iv, hiv⟩, by rw [hva]; rfl,
      cnfEmbedGoodG M, cnfEmbedGoodG_closed M hM, iv,
      M.cnfEmbed (cnfOfNat iv), hiv, hva,
      (envLookup_cnfEmbedGoodG M iv (M.cnfEmbed (cnfOfNat iv))).2 rfl⟩

theorem cnfEmbedF_eval_nat (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i a : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (ha : WellScopedChoraTerm d a = true)
    (h : WellScopedChora d 0 (cnfEmbedF i a) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi pt env =
      baseObj M.toUniverseModel (M.natEmbed iv)) :
    ChoraEvalWith M.toUniverseModel trPred (cnfEmbedF i a) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel a ha pt env =
        baseObj M.toUniverseModel (M.cnfEmbed (cnfOfNat iv)) :=
  cnfEmbedF_eval M hM trPred i a hi ha h pt env cEnv iv hiv

theorem univCarrierAtF_eval_nat (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (univCarrierAtF i u) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi pt env =
      baseObj M.toUniverseModel (M.natEmbed iv)) :
    ChoraEvalWith M.toUniverseModel trPred (univCarrierAtF i u) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel u hu pt env =
        baseObj M.toUniverseModel (univCarrier M (cnfOfNat iv)) := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF i) (andF (baseF u)
        (existsF (andF (cnfEmbedF (liftTerm 1 i) (var 0))
          (.u (var 0) (liftTerm 1 u)))))) = true := by
    simpa only [univCarrierAtF] using h
  have hiScope := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hbaseScope := wf_andF_left hrest
  have hExScope := wf_andF_right hrest
  have hExBody := wf_existsF_body hExScope
  have hCn := wf_andF_left hExBody
  have hUniv := wf_andF_right hExBody
  have hvar0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hli1 : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hlu1 : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  rw [choraEvalWith_proof_irrel M.toUniverseModel trPred (univCarrierAtF i u) h hcan
    pt env cEnv]
  change ChoraEvalWith M.toUniverseModel trPred
    (andF (stdNatF i) (andF (baseF u)
      (existsF (andF (cnfEmbedF (liftTerm 1 i) (var 0))
        (.u (var 0) (liftTerm 1 u)))))) hcan pt env cEnv ↔ _
  simp only [andF_eval_canon M.toUniverseModel trPred (stdNatF i)
    (andF (baseF u) (existsF (andF (cnfEmbedF (liftTerm 1 i) (var 0))
      (.u (var 0) (liftTerm 1 u))))) hcan hiScope hrest]
  simp only [andF_eval_canon M.toUniverseModel trPred (baseF u)
    (existsF (andF (cnfEmbedF (liftTerm 1 i) (var 0))
      (.u (var 0) (liftTerm 1 u)))) hrest hbaseScope hExScope]
  simp only [existsF_eval_canon M.toUniverseModel trPred
    (andF (cnfEmbedF (liftTerm 1 i) (var 0))
      (.u (var 0) (liftTerm 1 u))) hExScope hExBody]
  simp only [andF_eval_canon M.toUniverseModel trPred
    (cnfEmbedF (liftTerm 1 i) (var 0)) (.u (var 0) (liftTerm 1 u)) hExBody hCn hUniv]
  simp only [stdNatF_eval M.toUniverseModel trPred i hiScope hi]
  simp only [baseF_eval M.toUniverseModel trPred u hbaseScope hu]
  have hiv1 : ∀ y : HigherObj M.Carrier,
      ChoraEvalTerm M.toUniverseModel (liftTerm 1 i) hli1 pt (choraPushEnv y env) =
        baseObj M.toUniverseModel (M.natEmbed iv) := by
    intro y
    simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi, hiv]
  have hCnfEval : ∀ y : HigherObj M.Carrier,
      (ChoraEvalWith M.toUniverseModel trPred
          (cnfEmbedF (liftTerm 1 i) (var 0)) hCn pt (choraPushEnv y env) cEnv ↔
        y = baseObj M.toUniverseModel (M.cnfEmbed (cnfOfNat iv))) := by
    intro y
    have hE := cnfEmbedF_eval M hM trPred (liftTerm 1 i) (var 0) hli1 hvar0_1 hCn
      pt (choraPushEnv y env) cEnv iv (hiv1 y)
    rw [hE]
    simp [choraEvalTerm_var_zero]
  have hUnivEval : ∀ y : HigherObj M.Carrier,
      (ChoraEvalWith M.toUniverseModel trPred
          (.u (var 0) (liftTerm 1 u)) hUniv pt (choraPushEnv y env) cEnv ↔
        higherUniv M.toUniverseModel y
          (ChoraEvalTerm M.toUniverseModel u hu pt env)) := by
    intro y
    simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M.toUniverseModel d u _ hu]
  constructor
  · rintro ⟨⟨k, hk⟩, haf, y, hcnfEval, hunivEval⟩
    have hy : y = baseObj M.toUniverseModel (M.cnfEmbed (cnfOfNat iv)) :=
      (hCnfEval y).1 hcnfEval
    have huniv := (hUnivEval y).1 hunivEval
    rcases exists_baseObj_of_zero haf with ⟨uv, huv⟩
    rw [hy, huv] at huniv
    have huvfn : uv = M.univFn (M.cnfEmbed (cnfOfNat iv)) := by
      simpa [higherUniv, baseObj] using huniv
    rw [huv, huvfn]
  · intro hgoal
    refine ⟨⟨iv, hiv⟩, ?_, baseObj M.toUniverseModel (M.cnfEmbed (cnfOfNat iv)), ?_, ?_⟩
    · rw [hgoal]
      rfl
    · exact (hCnfEval _).2 rfl
    · rw [hUnivEval]
      rw [hgoal]
      rfl

private theorem truncApplyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (useTheta : Bool) (x w : ChoraTerm)
    (hx : WellScopedChoraTerm d x = true) (hw : WellScopedChoraTerm d w = true)
    (h : WellScopedChora d 0 (truncApplyF useTheta x w) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv wv : M.Carrier)
    (hxv : ChoraEvalTerm M x hx pt env = baseObj M xv)
    (hwv : ChoraEvalTerm M w hw pt env = baseObj M wv) :
    ChoraEvalWith M trPred (truncApplyF useTheta x w) h pt env cEnv ↔
      (if useTheta then wv = M.thetaFn xv else wv = M.univFn xv) := by
  cases useTheta with
  | false =>
      simp [truncApplyF, ChoraEvalWith, higherUniv, baseObj, hxv, hwv]
  | true =>
      simp [truncApplyF, ChoraEvalWith, higherTheta, baseObj, hxv, hwv]

private theorem truncOpAtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (useTheta : Bool) (u x y : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (truncOpAtF useTheta u x y) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv xv : M.Carrier)
    (huv : ChoraEvalTerm M u hu pt env = baseObj M uv)
    (hxv : ChoraEvalTerm M x hx pt env = baseObj M xv) :
    ChoraEvalWith M trPred (truncOpAtF useTheta u x y) h pt env cEnv ↔
      ∃ yv : M.Carrier, ChoraEvalTerm M y hy pt env = baseObj M yv ∧
        M.mem xv uv ∧
        ∃ wv : M.Carrier,
          (if useTheta then wv = M.thetaFn xv else wv = M.univFn xv) ∧
          ((M.mem wv uv ∧ yv = wv) ∨ (¬ M.mem wv uv ∧ yv = M.natEmbed 0)) := by
  have hcan : WellScopedChora d 0
      (andF (baseF u) (andF (baseF x) (andF (baseF y)
        (andF (.m x u) (truncWitnessF useTheta u x y))))) = true := by
    simpa only [truncOpAtF] using h
  have huScope := wf_andF_left hcan
  have hrest1 := wf_andF_right hcan
  have hxScope := wf_andF_left hrest1
  have hrest2 := wf_andF_right hrest1
  have hyScope := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hMemScope := wf_andF_left hrest3
  have hWitScope := wf_andF_right hrest3
  have hWitBody := wf_existsF_body hWitScope
  have hWBase := wf_andF_left hWitBody
  have hWrest := wf_andF_right hWitBody
  have hWApply := wf_andF_left hWrest
  have hWOr := wf_andF_right hWrest
  have ht0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlu1 : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  have hlx1 : WellScopedChoraTerm (d + 1) (liftTerm 1 x) = true :=
    wellScoped_liftTerm 1 hx
  have hly1 : WellScopedChoraTerm (d + 1) (liftTerm 1 y) = true :=
    wellScoped_liftTerm 1 hy
  have hWL : WellScopedChora (d + 1) 0
      (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0))) = true :=
    andF_wellScoped (memF_wellScoped ht0 hlu1) (eqF_wellScoped hly1 ht0)
  have hWR : WellScopedChora (d + 1) 0
      (andF (notF (.m (var 0) (liftTerm 1 u))) (zeroF (liftTerm 1 y))) = true :=
    andF_wellScoped (notF_wellScoped (memF_wellScoped ht0 hlu1))
      (zeroF_wellScoped hly1)
  rw [choraEvalWith_proof_irrel M trPred (truncOpAtF useTheta u x y) h hcan pt env cEnv]
  change ChoraEvalWith M trPred
    (andF (baseF u) (andF (baseF x) (andF (baseF y)
      (andF (.m x u) (truncWitnessF useTheta u x y))))) hcan pt env cEnv ↔ _
  simp only [andF_eval_canon M trPred (baseF u)
    (andF (baseF x) (andF (baseF y) (andF (.m x u) (truncWitnessF useTheta u x y))))
    hcan huScope hrest1]
  simp only [andF_eval_canon M trPred (baseF x)
    (andF (baseF y) (andF (.m x u) (truncWitnessF useTheta u x y))) hrest1 hxScope hrest2]
  simp only [andF_eval_canon M trPred (baseF y)
    (andF (.m x u) (truncWitnessF useTheta u x y)) hrest2 hyScope hrest3]
  simp only [andF_eval_canon M trPred (.m x u) (truncWitnessF useTheta u x y)
    hrest3 hMemScope hWitScope]
  simp only [truncWitnessF, existsF_eval_canon M trPred
    (andF (baseF (var 0)) (andF (truncApplyF useTheta (liftTerm 1 x) (var 0))
      (orF (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0)))
        (andF (notF (.m (var 0) (liftTerm 1 u))) (zeroF (liftTerm 1 y))))))
    hWitScope hWitBody]
  simp only [andF_eval_canon M trPred (baseF (var 0))
    (andF (truncApplyF useTheta (liftTerm 1 x) (var 0))
      (orF (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0)))
        (andF (notF (.m (var 0) (liftTerm 1 u))) (zeroF (liftTerm 1 y)))))
    hWitBody hWBase hWrest]
  simp only [andF_eval_canon M trPred (truncApplyF useTheta (liftTerm 1 x) (var 0))
    (orF (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0)))
      (andF (notF (.m (var 0) (liftTerm 1 u))) (zeroF (liftTerm 1 y))))
    hWrest hWApply hWOr]
  simp only [orF_eval_canon M trPred
    (andF (.m (var 0) (liftTerm 1 u)) (.e (liftTerm 1 y) (var 0)))
    (andF (notF (.m (var 0) (liftTerm 1 u))) (zeroF (liftTerm 1 y)))
    hWOr hWL hWR]
  simp only [andF_eval_canon M trPred (.m (var 0) (liftTerm 1 u))
    (.e (liftTerm 1 y) (var 0)) hWL (memF_wellScoped ht0 hlu1) (eqF_wellScoped hly1 ht0)]
  simp only [andF_eval_canon M trPred (notF (.m (var 0) (liftTerm 1 u)))
    (zeroF (liftTerm 1 y)) hWR (notF_wellScoped (memF_wellScoped ht0 hlu1))
    (zeroF_wellScoped hly1)]
  simp only [baseF_eval M trPred u huScope hu]
  simp only [baseF_eval M trPred x hxScope hx]
  simp only [baseF_eval M trPred y hyScope hy]
  simp only [baseF_eval M trPred (var 0) hWBase ht0]
  simp only [notF_eval M trPred (.m (var 0) (liftTerm 1 u))]
  simp only [zeroF_eval M trPred (liftTerm 1 y) _ hly1]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d x _ hx,
    choraEvalTerm_proof_irrel M d y _ hy, huv, hxv]
  cases useTheta
  all_goals
    simp only [truncApplyF, ChoraEvalWith]
    simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d u _ hu,
      choraEvalTerm_proof_irrel M d x _ hx,
      choraEvalTerm_proof_irrel M d y _ hy]
    simp only [Bool.false_eq_true, ite_true, ite_false]
    simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d u _ hu,
      choraEvalTerm_proof_irrel M d x _ hx,
      choraEvalTerm_proof_irrel M d y _ hy, huv, hxv, baseObj]
    constructor
    · rintro ⟨_, _, hyf, hxu, y1, hy1f, hop, hcase⟩
      rcases exists_baseObj_of_zero hy1f with ⟨wv, hwv⟩
      rw [hwv] at hop hcase
      simp only [baseObj] at hop hcase
      rcases exists_baseObj_of_zero hyf with ⟨yv, hyv⟩
      simp only [baseObj] at hyv
      simp only [higherTheta, higherUniv] at hop
      refine ⟨yv, hyv, hxu, wv, hop, ?_⟩
      rcases hcase with ⟨hm, hyw⟩ | ⟨hnm, hy0⟩
      · left
        constructor
        · simpa [higherMem, baseObj] using hm
        · simpa [baseObj] using (show (⟨0, yv⟩ : HigherObj M.Carrier) = ⟨0, wv⟩ from by
            rw [← hyv]; exact hyw)
      · right
        constructor
        · simpa [higherMem, baseObj] using hnm
        · simpa [baseObj] using (show (⟨0, yv⟩ : HigherObj M.Carrier) = ⟨0, M.natEmbed 0⟩ from by
            rw [← hyv]; exact hy0)
    · rintro ⟨yv, hyv, hxu, wv, hop, hcase⟩
      refine ⟨trivial, trivial, ?_, ?_, ⟨0, wv⟩, rfl, ?_, ?_⟩
      · simp [hyv]
      · simpa [higherMem, baseObj] using hxu
      · simpa [higherTheta, higherUniv, baseObj] using hop
      · rcases hcase with ⟨hm, hyw⟩ | ⟨hnm, hy0⟩
        · left
          constructor
          · simpa [higherMem, baseObj] using hm
          · simp [baseObj, hyv, hyw]
        · right
          constructor
          · simpa [higherMem, baseObj] using hnm
          · simp [baseObj, hyv, hy0]

theorem univAtF_eval_in (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u x y : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hx : WellScopedChoraTerm d x = true) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (univAtF u x y) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (α : CNFOrd) (xv : M.Carrier)
    (huV : ChoraEvalTerm M.toUniverseModel u hu pt env =
      baseObj M.toUniverseModel (univCarrier M α))
    (hxV : ChoraEvalTerm M.toUniverseModel x hx pt env =
      baseObj M.toUniverseModel xv)
    (hxmem : M.mem xv (univCarrier M α)) :
    ChoraEvalWith M.toUniverseModel trPred (univAtF u x y) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel y hy pt env =
        baseObj M.toUniverseModel (M.univFnAt α xv) := by
  have hmain := truncOpAtF_eval M.toUniverseModel trPred false u x y hu hx hy h
    pt env cEnv (univCarrier M α) xv huV hxV
  change ChoraEvalWith M.toUniverseModel trPred (truncOpAtF false u x y) h pt env cEnv ↔
    ChoraEvalTerm M.toUniverseModel y hy pt env =
      baseObj M.toUniverseModel (M.univFnAt α xv)
  rw [hmain]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  have hEq : (∃ yv : M.Carrier,
        ChoraEvalTerm M.toUniverseModel y hy pt env = baseObj M.toUniverseModel yv ∧
        M.mem xv (univCarrier M α) ∧
        ∃ wv : M.Carrier, wv = M.univFn xv ∧
          ((M.mem wv (univCarrier M α) ∧ yv = wv) ∨
            (¬ M.mem wv (univCarrier M α) ∧ yv = M.natEmbed 0))) ↔
      ChoraEvalTerm M.toUniverseModel y hy pt env =
        baseObj M.toUniverseModel (M.univFnAt α xv) := by
    by_cases hf : M.mem (M.univFn xv) (univCarrier M α)
    · have hAt : M.univFnAt α xv = M.univFn xv := hM.univFnAt_in α xv hxmem hf
      rw [hAt]
      constructor
      · rintro ⟨yv, hyv, _, wv, hwv, hcase⟩
        subst wv
        rcases hcase with ⟨hm, hyw⟩ | ⟨hnm, _⟩
        · rw [← hyw]
          exact hyv
        · exact absurd hf hnm
      · intro hy
        exact ⟨M.univFn xv, hy, hxmem, M.univFn xv, rfl, Or.inl ⟨hf, rfl⟩⟩
    · have hAt : M.univFnAt α xv = M.natEmbed 0 := hM.univFnAt_out α xv hxmem hf
      rw [hAt]
      constructor
      · rintro ⟨yv, hyv, _, wv, hwv, hcase⟩
        subst wv
        rcases hcase with ⟨hm, _⟩ | ⟨_, hyw⟩
        · exact absurd hm hf
        · rw [← hyw]
          exact hyv
      · intro hy
        exact ⟨M.natEmbed 0, hy, hxmem, M.univFn xv, rfl, Or.inr ⟨hf, rfl⟩⟩
  exact hEq

theorem thetaAtF_eval_in (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u x y : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hx : WellScopedChoraTerm d x = true) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (thetaAtF u x y) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (α : CNFOrd) (xv : M.Carrier)
    (huV : ChoraEvalTerm M.toUniverseModel u hu pt env =
      baseObj M.toUniverseModel (univCarrier M α))
    (hxV : ChoraEvalTerm M.toUniverseModel x hx pt env =
      baseObj M.toUniverseModel xv)
    (hxmem : M.mem xv (univCarrier M α)) :
    ChoraEvalWith M.toUniverseModel trPred (thetaAtF u x y) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel y hy pt env =
        baseObj M.toUniverseModel (M.thetaFnAt α xv) := by
  have hmain := truncOpAtF_eval M.toUniverseModel trPred true u x y hu hx hy h
    pt env cEnv (univCarrier M α) xv huV hxV
  change ChoraEvalWith M.toUniverseModel trPred (truncOpAtF true u x y) h pt env cEnv ↔
    ChoraEvalTerm M.toUniverseModel y hy pt env =
      baseObj M.toUniverseModel (M.thetaFnAt α xv)
  rw [hmain]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  have hEq : (∃ yv : M.Carrier,
        ChoraEvalTerm M.toUniverseModel y hy pt env = baseObj M.toUniverseModel yv ∧
        M.mem xv (univCarrier M α) ∧
        ∃ wv : M.Carrier, wv = M.thetaFn xv ∧
          ((M.mem wv (univCarrier M α) ∧ yv = wv) ∨
            (¬ M.mem wv (univCarrier M α) ∧ yv = M.natEmbed 0))) ↔
      ChoraEvalTerm M.toUniverseModel y hy pt env =
        baseObj M.toUniverseModel (M.thetaFnAt α xv) := by
    by_cases hf : M.mem (M.thetaFn xv) (univCarrier M α)
    · have hAt : M.thetaFnAt α xv = M.thetaFn xv := hM.thetaFnAt_in α xv hxmem hf
      rw [hAt]
      constructor
      · rintro ⟨yv, hyv, _, wv, hwv, hcase⟩
        subst wv
        rcases hcase with ⟨hm, hyw⟩ | ⟨hnm, _⟩
        · rw [← hyw]
          exact hyv
        · exact absurd hf hnm
      · intro hy
        exact ⟨M.thetaFn xv, hy, hxmem, M.thetaFn xv, rfl, Or.inl ⟨hf, rfl⟩⟩
    · have hAt : M.thetaFnAt α xv = M.natEmbed 0 := hM.thetaFnAt_out α xv hxmem hf
      rw [hAt]
      constructor
      · rintro ⟨yv, hyv, _, wv, hwv, hcase⟩
        subst wv
        rcases hcase with ⟨hm, _⟩ | ⟨_, hyw⟩
        · exact absurd hm hf
        · rw [← hyw]
          exact hyv
      · intro hy
        exact ⟨M.natEmbed 0, hy, hxmem, M.thetaFn xv, rfl, Or.inr ⟨hf, rfl⟩⟩
  exact hEq
