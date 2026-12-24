/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxCnfEvalF

/-!
# Semantic evaluation of the branch premises of the original graph

This helper module evaluates the zero-branch and recursive-branch premises of
`origCnfF`, and then proves the evaluation theorem for `origCnfF` itself.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
/-- Semantic evaluation of the zero-branch premise. -/
theorem origCnfBaseBodyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origCnfBaseBodyF i c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCnfBaseBodyF i c) h x env cEnv ↔
      iv = 0 ∧ cv = 0 := by
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have h3 := wf_andF_left hrest2
  have h4 := wf_andF_right hrest2
  unfold origCnfBaseBodyF
  rw [andF_eval_canon M trPred _ _ h h1 hrest]
  rw [andF_eval_canon M trPred _ _ hrest h2 hrest2]
  rw [andF_eval_canon M trPred _ _ hrest2 h3 h4]
  rw [stdNatF_eval M trPred i h1 hi x env cEnv,
    stdNatF_eval M trPred c h2 hc x env cEnv,
    zeroF_eval M trPred i h3 hi x env cEnv,
    zeroF_eval M trPred c h4 hc x env cEnv]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    exact ⟨M.natEmbed_inj (baseObj_injective M (hie.symm.trans h1)),
      M.natEmbed_inj (baseObj_injective M (hce.symm.trans h2))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨0, hie⟩, ⟨0, hce⟩, hie, hce⟩

/-- Semantic evaluation of the recursive-branch premise. -/
theorem origCnfStepBodyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i c G : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfStepBodyF.{u} i c G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCnfStepBodyF.{u} i c G) h x env cEnv ↔
      ∃ av bv : ℕ, 2 ≤ iv + 1 ∧
        higherMem M (baseObj M (M.natEmbed (Nat.pair
          ((minFacSplit (iv + 1)).1 - 1) av))) (ChoraEvalTerm M G hG x env) ∧
        higherMem M (baseObj M (M.natEmbed (Nat.pair
          ((minFacSplit (iv + 1)).2 - 1) bv))) (ChoraEvalTerm M G hG x env) ∧
        OmegaPowAddSem av bv cv := by
  have hstdI := wf_andF_left h
  have hrest := wf_andF_right h
  have hstdC := wf_andF_left hrest
  have hex := wf_andF_right hrest
  have hex1 := wf_existsF_body hex
  have hbody := wf_existsF_body hex1
  have hs1 := wf_andF_left hbody
  have hb2 := wf_andF_right hbody
  have hs0 := wf_andF_left hb2
  have hb3 := wf_andF_right hb2
  have hsplit := wf_andF_left hb3
  have hchild := wf_andF_right hb3
  have hl2i : WellScopedChoraTerm (d + 2) (liftTerm 2 i) = true :=
    wellScoped_liftTerm 2 hi
  have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true :=
    wellScoped_liftTerm 2 hc
  have hl2G : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  have hlv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hlv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  unfold origCnfStepBodyF
  rw [andF_eval_canon M trPred _ _ h hstdI hrest]
  rw [andF_eval_canon M trPred _ _ hrest hstdC hex]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨_, _, y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv y1 env) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hbody hs1 hb2 x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv] at hy0
    rcases hy0 with ⟨hsv1, hy0⟩
    rw [andF_eval_canon M trPred _ _ hb2 hs0 hb3 x _ cEnv] at hy0
    rcases hy0 with ⟨hsv0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hb3 hsplit hchild x _ cEnv] at hy0
    rcases hy0 with ⟨hsplE, hchE⟩
    rcases (stdNatF_eval M trPred (var 1) hs1 hlv1 x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv).1 hsv1 with ⟨av, hav0⟩
    rcases (stdNatF_eval M trPred (var 0) hs0 hlv0 x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv).1 hsv0 with ⟨bv, hbv0⟩
    have hy1e : ChoraEvalTerm M (var 1) hlv1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hlv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hy0e : ChoraEvalTerm M (var 0) hlv0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hlv0
    have hy1v : y1 = baseObj M (M.natEmbed av) := by rw [← hy1e]; exact hav0
    have hy0v : y0 = baseObj M (M.natEmbed bv) := by rw [← hy0e]; exact hbv0
    have hlie : ChoraEvalTerm M (liftTerm 2 i) hl2i x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed iv) := by
      rw [eval_lift2 M i hl2i y0 y1 x env hi, hie]
    have hlce : ChoraEvalTerm M (liftTerm 2 c) hl2c x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hl2c y0 y1 x env hc, hce]
    have havE : ChoraEvalTerm M (var 1) hlv1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed av) := by
      rw [hy1e]; exact hy1v
    have hbvE : ChoraEvalTerm M (var 0) hlv0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed bv) := by
      rw [hy0e]; exact hy0v
    have hsp := (origCnfSplitFromF_eval M trPred (liftTerm 2 i) (var 1) (var 0)
      hl2i hlv1 hlv0 hsplit x _ cEnv iv av bv hlie havE hbvE).1 hsplE
    have hch := (origCnfChildrenF_eval M trPred (var 1) (var 0) (liftTerm 2 c)
      (liftTerm 2 G) hlv1 hlv0 hl2c hl2G hchild x _ cEnv av bv cv
      havE hbvE hlce).1 hchE
    rw [eval_lift2 M G hl2G y0 y1 x env hG] at hch
    rcases hch with ⟨ac, bc, hm1, hm2, hsem⟩
    have hidx1 : (minFacSplit (iv + 1)).1 - 1 = av := by rw [hsp.2]; simp
    have hidx2 : (minFacSplit (iv + 1)).2 - 1 = bv := by rw [hsp.2]; simp
    refine ⟨ac, bc, hsp.1, ?_, ?_, hsem⟩
    · rw [hidx1]; exact hm1
    · rw [hidx2]; exact hm2
  · rintro ⟨ac, bc, h2le, hm1, hm2, hsem⟩
    let p : ℕ := (minFacSplit (iv + 1)).1 - 1
    let q : ℕ := (minFacSplit (iv + 1)).2 - 1
    have hpq : minFacSplit (iv + 1) = (p + 1, q + 1) := by
      have h1 : 1 ≤ (minFacSplit (iv + 1)).1 := (minFacSplit_spec (m := iv + 1) (by omega)).2.2.1
      have h2 : 1 ≤ (minFacSplit (iv + 1)).2 := (minFacSplit_spec (m := iv + 1) (by omega)).2.2.2
      refine Prod.ext ?_ ?_
      · change (minFacSplit (iv + 1)).1 = p + 1
        dsimp [p]; omega
      · change (minFacSplit (iv + 1)).2 = q + 1
        dsimp [q]; omega
    have hstdIE : ChoraEvalWith M trPred (stdNatF i) hstdI x env cEnv :=
      (stdNatF_eval M trPred i hstdI hi x env cEnv).2 ⟨iv, hie⟩
    have hstdCE : ChoraEvalWith M trPred (stdNatF c) hstdC x env cEnv :=
      (stdNatF_eval M trPred c hstdC hc x env cEnv).2 ⟨cv, hce⟩
    constructor
    · exact hstdIE
    · constructor
      · exact hstdCE
      · refine ⟨baseObj M (M.natEmbed p), ?_⟩
        rw [existsF_eval_canon M trPred _ hex1 hbody x
          (choraPushEnv (baseObj M (M.natEmbed p)) env) cEnv]
        refine ⟨baseObj M (M.natEmbed q), ?_⟩
        rw [andF_eval_canon M trPred _ _ hbody hs1 hb2 x _ cEnv]
        constructor
        · exact (stdNatF_eval M trPred (var 1) hs1 hlv1 x _ cEnv).2 ⟨p, by
            rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q)) x
              (choraPushEnv (baseObj M (M.natEmbed p)) env) hlv1]
            exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed p)) x env _⟩
        · rw [andF_eval_canon M trPred _ _ hb2 hs0 hb3 x _ cEnv]
          constructor
          · exact (stdNatF_eval M trPred (var 0) hs0 hlv0 x _ cEnv).2 ⟨q,
              choraEvalTerm_var_zero M (baseObj M (M.natEmbed q)) x _ hlv0⟩
          · rw [andF_eval_canon M trPred _ _ hb3 hsplit hchild x _ cEnv]
            constructor
            · apply (origCnfSplitFromF_eval M trPred (liftTerm 2 i) (var 1) (var 0)
                hl2i hlv1 hlv0 hsplit x _ cEnv iv p q ?_ ?_ ?_).2 ⟨h2le, hpq⟩
              · rw [eval_lift2 M i hl2i _ _ x env hi, hie]
              · rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q)) x
                  (choraPushEnv (baseObj M (M.natEmbed p)) env) hlv1]
                exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed p)) x env _
              · exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed q)) x _ hlv0
            · refine (origCnfChildrenF_eval M trPred (var 1) (var 0) (liftTerm 2 c)
                (liftTerm 2 G) hlv1 hlv0 hl2c hl2G hchild x _ cEnv p q cv
                ?_ ?_ ?_).2 ⟨ac, bc, ?_, ?_, hsem⟩
              · rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q)) x
                  (choraPushEnv (baseObj M (M.natEmbed p)) env) hlv1]
                exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed p)) x env _
              · exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed q)) x _ hlv0
              · rw [eval_lift2 M c hl2c _ _ x env hc, hce]
              · rw [eval_lift2 M G hl2G _ _ x env hG]; exact hm1
              · rw [eval_lift2 M G hl2G _ _ x env hG]; exact hm2

/-- Value-level reading of the zero-branch premise. -/
theorem origCnfBaseBodyF_eval_y (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (origCnfBaseBodyF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origCnfBaseBodyF a b) h x env cEnv ↔
      ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed 0) ∧
      ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed 0) := by
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have h3 := wf_andF_left hrest2
  have h4 := wf_andF_right hrest2
  unfold origCnfBaseBodyF
  rw [andF_eval_canon M trPred _ _ h h1 hrest]
  rw [andF_eval_canon M trPred _ _ hrest h2 hrest2]
  rw [andF_eval_canon M trPred _ _ hrest2 h3 h4]
  rw [zeroF_eval M trPred a h3 ha x env cEnv,
    zeroF_eval M trPred b h4 hb x env cEnv]
  constructor
  · rintro ⟨_, _, hza, hzb⟩; exact ⟨hza, hzb⟩
  · rintro ⟨hza, hzb⟩
    exact ⟨(stdNatF_eval M trPred a h1 ha x env cEnv).2 ⟨0, hza⟩,
      (stdNatF_eval M trPred b h2 hb x env cEnv).2 ⟨0, hzb⟩, hza, hzb⟩

/-- Semantic evaluation of the zero branch. -/
theorem origCnfBaseRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfBaseRuleF G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origCnfBaseRuleF G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair 0 0)))
        (ChoraEvalTerm M G hG x env) := by
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have hbody := wf_impF_left h2
  have hpair := wf_impF_right h2
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hl2G : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  unfold origCnfBaseRuleF
  rw [forallF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · intro H
    let z : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    have H1 := H z
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv z env) cEnv] at H1
    have H2 := H1 z
    rw [impF_eval_canon M trPred _ _ h2 hbody hpair x
      (choraPushEnv z (choraPushEnv z env)) cEnv] at H2
    have hze : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv z (choraPushEnv z env)) = baseObj M (M.natEmbed 0) := by
      rw [choraEvalTerm_var_succ_auto M z x (choraPushEnv z env) hv1]
      exact choraEvalTerm_var_zero M z x env _
    have hz0 : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv z (choraPushEnv z env)) = baseObj M (M.natEmbed 0) :=
      choraEvalTerm_var_zero M z x (choraPushEnv z env) hv0
    have hbodyE := (origCnfBaseBodyF_eval_y M trPred (var 1) (var 0) hv1 hv0 hbody
      x (choraPushEnv z (choraPushEnv z env)) cEnv).2 ⟨hze, hz0⟩
    have hpE := H2 hbodyE
    have hm := (origCnfPairMemF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 G)
      hv1 hv0 hl2G hpair x (choraPushEnv z (choraPushEnv z env)) cEnv 0 0
      hze hz0).1 hpE
    rwa [eval_lift2 M G hl2G z z x env hG] at hm
  · intro hmem y1
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv y1 env) cEnv]
    intro y2
    rw [impF_eval_canon M trPred _ _ h2 hbody hpair x
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
    intro hbodyE
    have hy1e : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y2 x (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hy0e : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = y2 :=
      choraEvalTerm_var_zero M y2 x (choraPushEnv y1 env) hv0
    have hb := (origCnfBaseBodyF_eval_y M trPred (var 1) (var 0) hv1 hv0 hbody
      x (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1 hbodyE
    have hy1v : y1 = baseObj M (M.natEmbed 0) := by rw [← hy1e]; exact hb.1
    have hy2v : y2 = baseObj M (M.natEmbed 0) := by rw [← hy0e]; exact hb.2
    have hy1e0 : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) := by
      rw [hy1e]; exact hy1v
    have hy0e0 : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) := by
      rw [hy0e]; exact hy2v
    have hmem' : higherMem M (baseObj M (M.natEmbed (Nat.pair 0 0)))
        (ChoraEvalTerm M (liftTerm 2 G) hl2G x
          (choraPushEnv y2 (choraPushEnv y1 env))) := by
      rw [eval_lift2 M G hl2G y2 y1 x env hG]
      exact hmem
    exact (origCnfPairMemF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 G)
      hv1 hv0 hl2G hpair x (choraPushEnv y2 (choraPushEnv y1 env)) cEnv 0 0
      hy1e0 hy0e0).2 hmem'

/-- Semantic closedness under the zero branch. -/
def CnfBaseClosedSem (M : UniverseModel.{u}) (G : HigherObj M.Carrier) : Prop :=
  higherMem M (baseObj M (M.natEmbed (Nat.pair 0 0))) G

/-- Semantic closedness under the recursive branch. -/
def CnfStepClosedSem (M : UniverseModel.{u}) (G : HigherObj M.Carrier) : Prop :=
  ∀ (i c ac bc : ℕ), 2 ≤ i + 1 →
    higherMem M (baseObj M (M.natEmbed (Nat.pair
      ((minFacSplit (i + 1)).1 - 1) ac))) G →
    higherMem M (baseObj M (M.natEmbed (Nat.pair
      ((minFacSplit (i + 1)).2 - 1) bc))) G →
    OmegaPowAddSem ac bc c →
    higherMem M (baseObj M (M.natEmbed (Nat.pair i c))) G

/-- Semantic closedness of a graph under both branches. -/
def CnfClosedSem (M : UniverseModel.{u}) (G : HigherObj M.Carrier) : Prop :=
  CnfBaseClosedSem M G ∧ CnfStepClosedSem M G

/-- Semantic evaluation of the recursive branch. -/
theorem origCnfStepRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfStepRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origCnfStepRuleF.{u} G) h x env cEnv ↔
      CnfStepClosedSem M (ChoraEvalTerm M G hG x env) := by
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have hbody := wf_impF_left h2
  have hpair := wf_impF_right h2
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hl2G : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  have hsI := wf_andF_left hbody
  have hrestb := wf_andF_right hbody
  have hsC := wf_andF_left hrestb
  have hex := wf_andF_right hrestb
  have hex1 := wf_existsF_body hex
  have hex2 := wf_existsF_body hex1
  have hsV1 := wf_andF_left hex2
  have hb2 := wf_andF_right hex2
  have hsV0 := wf_andF_left hb2
  have hb3 := wf_andF_right hb2
  have hsplit := wf_andF_left hb3
  have hchild := wf_andF_right hb3
  unfold origCnfStepRuleF
  rw [forallF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · intro H i c ac bc h2le hm1 hm2 hsem
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed i)
    let y2 : HigherObj M.Carrier := baseObj M (M.natEmbed c)
    have H1 := H y1
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv y1 env) cEnv] at H1
    have H2 := H1 y2
    rw [impF_eval_canon M trPred _ _ h2 hbody hpair x
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at H2
    have hy1e : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = baseObj M (M.natEmbed i) := by
      rw [choraEvalTerm_var_succ_auto M y2 x (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hy0e : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = baseObj M (M.natEmbed c) :=
      choraEvalTerm_var_zero M y2 x (choraPushEnv y1 env) hv0
    have hbodyE : ChoraEvalWith M trPred (origCnfStepBodyF.{u} (var 1) (var 0)
        (liftTerm 2 G)) hbody x (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (origCnfStepBodyF_eval M trPred (var 1) (var 0) (liftTerm 2 G)
        hv1 hv0 hl2G hbody x _ cEnv i c hy1e hy0e).2
        ⟨ac, bc, h2le, by
          rw [eval_lift2 M G hl2G y2 y1 x env hG]; exact hm1, by
          rw [eval_lift2 M G hl2G y2 y1 x env hG]; exact hm2, hsem⟩
    have hpE := H2 hbodyE
    have hm := (origCnfPairMemF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 G)
      hv1 hv0 hl2G hpair x (choraPushEnv y2 (choraPushEnv y1 env)) cEnv i c
      hy1e hy0e).1 hpE
    rwa [eval_lift2 M G hl2G y2 y1 x env hG] at hm
  · intro hsem y1
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv y1 env) cEnv]
    intro y2
    rw [impF_eval_canon M trPred _ _ h2 hbody hpair x
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
    intro hbodyE0
    have hbodyE := hbodyE0
    unfold origCnfStepBodyF at hbodyE
    rw [andF_eval_canon M trPred _ _ hbody hsI hrestb x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hsvI, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hrestb hsC hex x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hsvC, hbodyE⟩
    have hy1e : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y2 x (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hy0e : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y2 (choraPushEnv y1 env)) = y2 :=
      choraEvalTerm_var_zero M y2 x (choraPushEnv y1 env) hv0
    rcases (stdNatF_eval M trPred (var 1) hsI hv1 x
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1 hsvI with ⟨iv, hiv⟩
    rcases (stdNatF_eval M trPred (var 0) hsC hv0 x
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1 hsvC with ⟨cv, hcv⟩
    have hiv' : y1 = baseObj M (M.natEmbed iv) := by rw [← hy1e]; exact hiv
    have hcv' : y2 = baseObj M (M.natEmbed cv) := by rw [← hy0e]; exact hcv
    have hstep := (origCnfStepBodyF_eval M trPred (var 1) (var 0) (liftTerm 2 G)
      hv1 hv0 hl2G hbody x _ cEnv iv cv (by rw [hy1e]; exact hiv')
      (by rw [hy0e]; exact hcv')).1 hbodyE0
    rw [eval_lift2 M G hl2G y2 y1 x env hG] at hstep
    rcases hstep with ⟨ac, bc, h2le, hm1, hm2, hOm⟩
    have hmem := hsem iv cv ac bc h2le hm1 hm2 hOm
    have hmem' : higherMem M (baseObj M (M.natEmbed (Nat.pair iv cv)))
        (ChoraEvalTerm M (liftTerm 2 G) hl2G x
          (choraPushEnv y2 (choraPushEnv y1 env))) := by
      rw [eval_lift2 M G hl2G y2 y1 x env hG]
      exact hmem
    exact (origCnfPairMemF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 G)
      hv1 hv0 hl2G hpair x (choraPushEnv y2 (choraPushEnv y1 env)) cEnv iv cv
      (by rw [hy1e]; exact hiv') (by rw [hy0e]; exact hcv')).2 hmem'

/-- Semantic evaluation of the closedness formula. -/
theorem origCnfClosedF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfClosedF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origCnfClosedF.{u} G) h x env cEnv ↔
      CnfClosedSem M (ChoraEvalTerm M G hG x env) := by
  have hb := wf_andF_left h
  have hs := wf_andF_right h
  unfold origCnfClosedF
  rw [andF_eval_canon M trPred _ _ h hb hs x env cEnv]
  rw [origCnfBaseRuleF_eval M trPred G hG hb x env cEnv]
  rw [origCnfStepRuleF_eval M trPred G hG hs x env cEnv]
  rfl
