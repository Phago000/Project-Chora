/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormClosedEvalF
public import Chora.OrigDefEval
/-!
# Semantic evaluation of the inner layers of the formula clauses

For each of the six formula clauses (`bot`, `mem`, `rel`, `neg`, `imp`, `ex`) we
evaluate the antecedent extension `origSatForm<Clause>ExtraF` and the
right-hand side `origSatForm<Clause>RhsF` at the six-push rule environment
`origRuleEnv A B C D E F Fin.elim0`, using the canonical satisfaction-atom
bridges `origFormSatAtF_eval_canonical` and `origTermSatAtF_eval_canonical`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-! ## Semantic code-shape predicates -/

/-- `v` is the singleton code of a symbol satisfying the predicate `P`. -/
def FormSymCode (P : ℕ → Prop) (v : ℕ) : Prop :=
  ∃ sv : ℕ, P sv ∧ v = origEncode [sv]

/-- `v` is a valid syntax triple code of kind `kc` (0 term, 1 list, 2 formula). -/
def FormSyntaxChildCode (useTheta : Bool) (kc : ℕ) (v : ℕ) : Prop :=
  (kc = 0 ∧ ∃ t : OrigTerm,
    (useTheta = false → hasThetaTerm t = false) ∧ v = origSyntaxTermCode t) ∨
  (kc = 1 ∧ ∃ ts : OrigTermList,
    (useTheta = false → hasThetaTermList ts = false) ∧
      v = origSyntaxListCode ts ∧ 0 = ts.len) ∨
  (kc = 2 ∧ ∃ P : OrigFormula,
    (useTheta = false → hasTheta P = false) ∧ v = origMetaCode P)

/-- Binary code shape `[pre] ++ P ++ [mid] ++ Q ++ [post]`. -/
def FormBinCode (Ppre Pmid Ppost : ℕ → Prop) (p q v : ℕ) : Prop :=
  ∃ spre smid spost : ℕ, Ppre spre ∧ Pmid smid ∧ Ppost spost ∧
    ∃ P Q : List ℕ, p = origEncode P ∧ q = origEncode Q ∧
      v = origEncode ([spre] ++ P ++ [smid] ++ Q ++ [spost])

/-- Unparenthesised infix code shape `P ++ [mid] ++ Q` (verbatim Japanese `t₁ ∈ t₂`). -/
def FormInfixCode (Pmid : ℕ → Prop) (p q v : ℕ) : Prop :=
  ∃ smid : ℕ, Pmid smid ∧
    ∃ P Q : List ℕ, p = origEncode P ∧ q = origEncode Q ∧
      v = origEncode (P ++ [smid] ++ Q)

/-- Negation code shape `[neg] ++ [lp] ++ P ++ [rp]`. -/
def FormNegCode (Pneg Plp Prp : ℕ → Prop) (p v : ℕ) : Prop :=
  ∃ sneg slp srp : ℕ, Pneg sneg ∧ Plp slp ∧ Prp srp ∧
    ∃ P : List ℕ, p = origEncode P ∧
      v = origEncode ([sneg] ++ [slp] ++ P ++ [srp])

/-- Existential code shape `[ex] ++ [var i] ++ [lp] ++ P ++ [rp]`. -/
def FormExCode (Pex Plp Prp : ℕ → Prop) (Pvar : ℕ → ℕ → Prop)
    (i p v : ℕ) : Prop :=
  ∃ sex sv slp srp : ℕ, Pex sex ∧ Plp slp ∧ Prp srp ∧
    Pvar i sv ∧ ∃ P : List ℕ, p = origEncode P ∧
      v = origEncode ([sex] ++ [sv] ++ [slp] ++ P ++ [srp])

/-- Relation-shape code: a relation symbol on a valid term-list code. -/
def FormRelCode (Prel : ℕ → ℕ → ℕ → Prop)
    (useTheta : Bool) (args v : ℕ) : Prop :=
  ∃ (rn ar : ℕ) (ts : OrigTermList) (sv : ℕ) (B : List ℕ),
    (useTheta = false → hasThetaTermList ts = false) ∧
    args = origSyntaxListCode ts ∧ ar = ts.len ∧
    Prel rn ar sv ∧ args = origEncode B ∧ v = origEncode ([sv] ++ B)

/-! ## Environment and connective helpers -/

/-- The value of variable `k` in the six-push rule environment. -/
theorem formEval_var0_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 0) = true) :
    ChoraEvalTerm M (var 0) h x (origRuleEnv A B C D E F Fin.elim0) = F := by
  simp only [origRuleEnv]
  exact choraEvalTerm_var_zero M F x _ h

theorem formEval_var1_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 1) = true) :
    ChoraEvalTerm M (var 1) h x (origRuleEnv A B C D E F Fin.elim0) = E := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h]
  exact choraEvalTerm_var_zero M E x _ _

theorem formEval_var2_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 2) = true) :
    ChoraEvalTerm M (var 2) h x (origRuleEnv A B C D E F Fin.elim0) = D := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _]
  exact choraEvalTerm_var_zero M D x _ _

theorem formEval_var3_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 3) = true) :
    ChoraEvalTerm M (var 3) h x (origRuleEnv A B C D E F Fin.elim0) = C := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _]
  exact choraEvalTerm_var_zero M C x _ _

theorem formEval_var4_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 4) = true) :
    ChoraEvalTerm M (var 4) h x (origRuleEnv A B C D E F Fin.elim0) = B := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _]
  exact choraEvalTerm_var_zero M B x _ _

theorem formEval_var5_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 5) = true) :
    ChoraEvalTerm M (var 5) h x (origRuleEnv A B C D E F Fin.elim0) = A := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _,
    choraEvalTerm_var_succ_auto M B x _ _]
  exact choraEvalTerm_var_zero M A x _ _

private theorem formEqF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.e u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h x env cEnv ↔
      ChoraEvalTerm M u hu x env = ChoraEvalTerm M v hv x env := by
  change ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 x env =
    ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 x env ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu, choraEvalTerm_proof_irrel M d v _ hv]

theorem formBaseF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (baseF t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (baseF t) h x env cEnv ↔ (ChoraEvalTerm M t ht x env).1 = 0 := by
  rw [choraEvalWith_cd_drop M trPred (baseF t) (baseF_wellScoped ht) h x env cEnv]
  exact baseF_eval M trPred t (baseF_wellScoped ht) ht x env Fin.elim0

private theorem formCodeSymAt_eval {R : ℕ → Prop} (r : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (c : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxSymAtF.{u} r c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymAtF.{u} r c) h x env cEnv ↔
      FormSymCode R cv := by
  rw [choraEvalWith_cd_drop M trPred _ (origSyntaxSymAtF_wellScoped r hc) h x env cEnv]
  exact origSyntaxSymAtF_eval_nat r M trPred c hc (origSyntaxSymAtF_wellScoped r hc) x env
    Fin.elim0 cv hce

private theorem formSyntaxChildF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (useTheta : Bool) (kc : ℕ)
    {d cd : ℕ} (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxChildF.{u} kc useTheta c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxChildF.{u} kc useTheta c) h x env cEnv ↔
      FormSyntaxChildCode useTheta kc cv := by
  have h0 := origSyntaxChildF_wellScoped (kc := kc) (useTheta := useTheta) hc
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origSyntaxChildF
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hkindW := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have harityW := wf_andF_left hrest
  have hgenW := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0] at hy0
    rcases hy0 with ⟨hkE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0] at hrestE
    rcases hrestE with ⟨haE, hgenE⟩
    have hk1 := (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).1 hkE
    have hk0 := (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).1 haE
    have h1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have h0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    have hkev : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) :=
      h1e.trans hk1
    have h0ev : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
      h0e.trans hk0
    have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
    have hgen := (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
      hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 hkev hcev h0ev).1 hgenE
    rcases hgen with ⟨hk, _, t, ht, hcv⟩ | ⟨hk, ts, hts, hcv, hlen⟩ | ⟨hk, _, P, hP, hcv⟩
    · exact Or.inl ⟨hk, t, ht, hcv⟩
    · exact Or.inr (Or.inl ⟨hk, ts, hts, hcv, hlen⟩)
    · exact Or.inr (Or.inr ⟨hk, P, hP, hcv⟩)
  · intro hcode
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed kc)
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).2 (by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _)
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).2
        (choraEvalTerm_var_zero M y0 x _ hvar0)
    · have h1e : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) := by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      have h0e : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
        choraEvalTerm_var_zero M y0 x _ hvar0
      have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
      refine (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
        hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 h1e hcev h0e).2 ?_
      rcases hcode with ⟨hk, t, ht, hcv⟩ | ⟨hk, ts, hts, hcv, hlen⟩ | ⟨hk, P, hP, hcv⟩
      · exact Or.inl ⟨hk, rfl, t, ht, hcv⟩
      · exact Or.inr (Or.inl ⟨hk, ts, hts, hcv, hlen⟩)
      · exact Or.inr (Or.inr ⟨hk, rfl, P, hP, hcv⟩)

/-! ## False-formula and relation-application clauses -/

theorem origSatFormBotExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier) (fv : ℕ)
    (hFv : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormBotExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormBotExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormSymCode OrigSymBotPred fv := by
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hF0 : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hFv
  have heval := formCodeSymAt_eval origSymBotR M trPred (var 0) hvar0 h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv fv hF0
  change ChoraEvalWith M trPred (origSyntaxSymAtF origSymBotR (var 0)) h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv ↔ FormSymCode OrigSymBotPred fv
  exact heval

theorem origSatFormBotRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd (origSatFormBotRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormBotRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔ False := by
  have hvar4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (by omega)
  have heq := formEqF_eval M trPred (var 4) (var 4) hvar4 hvar4 h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv
  unfold origSatFormBotRhsF
  rw [notF_eval_canon M trPred (.e (var 4) (var 4)) h h x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [heq]
  simp

theorem origSatFormRelRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd (origSatFormRelRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormRelRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔ False := by
  have hvar4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (by omega)
  have heq := formEqF_eval M trPred (var 4) (var 4) hvar4 hvar4 h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv
  unfold origSatFormRelRhsF
  rw [notF_eval_canon M trPred (.e (var 4) (var 4)) h h x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [heq]
  simp
/-! ## General-`cd` atom evaluations for canonical right-hand sides -/

theorem formMemF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  rw [choraEvalWith_cd_drop M trPred (.m u v) (memF_wellScoped hu hv) h a env cEnv]
  exact memF_eval_canon_export M trPred u v hu hv (memF_wellScoped hu hv) a env Fin.elim0

theorem formIsBlock1F_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (isBlock1F t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isBlock1F t) h x env cEnv ↔
      (ChoraEvalTerm M t ht x env).1 = 1 := by
  rw [choraEvalWith_cd_drop M trPred (isBlock1F t) (isBlock1F_wellScoped ht) h x env cEnv]
  exact isBlock1F_eval M trPred t ht (isBlock1F_wellScoped ht) x env Fin.elim0

theorem formIsLayer12LikeF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (isLayer12LikeF t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isLayer12LikeF t) h x env cEnv ↔
      IsLayer12Like M (ChoraEvalTerm M t ht x env) := by
  rw [choraEvalWith_cd_drop M trPred (isLayer12LikeF t) (isLayer12LikeF_wellScoped ht) h x env cEnv]
  exact isLayer12LikeF_eval M trPred t ht (isLayer12LikeF_wellScoped ht) x env Fin.elim0

theorem formEnvUpdateF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (E i y E' : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hi : WellScopedChoraTerm d i = true) (hy : WellScopedChoraTerm d y = true)
    (hE' : WellScopedChoraTerm d E' = true)
    (h : WellScopedChora d cd (envUpdateF E i y E') = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envUpdateF E i y E') h x env cEnv ↔
      ∃ (iv : ℕ) (yv : M.Carrier),
        ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M y hy x env = baseObj M yv ∧
        EnvUpdateSem M (ChoraEvalTerm M E hE x env) iv yv
          (ChoraEvalTerm M E' hE' x env) := by
  rw [choraEvalWith_cd_drop M trPred (envUpdateF E i y E') (envUpdateF_wellScoped hE hi hy hE') h x env cEnv]
  exact envUpdateF_eval M trPred E i y E' hE hi hy hE' (envUpdateF_wellScoped hE hi hy hE') x env Fin.elim0
/-! ## Canonical right-hand sides: negation and implication -/

theorem origSatFormNegRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k dv : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hD : D = baseObj M.toUniverseModel (M.natEmbed dv))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 cd (origSatFormNegRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatFormNegRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ¬ ∃ P : OrigFormula, dv = origMetaCode P ∧ OrigFormTruth hDom useTheta k P C := by
  have hvar5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hvar5 x (origRuleEnv A B C D E F Fin.elim0) = A :=
    formEval_var5_ruleEnv M.toUniverseModel A B C D E F x hvar5
  have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) = D :=
    formEval_var2_ruleEnv M.toUniverseModel A B C D E F x hvar2
  have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x (origRuleEnv A B C D E F Fin.elim0) = C :=
    formEval_var3_ruleEnv M.toUniverseModel A B C D E F x hvar3
  have hEnv1 : (ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x
      (origRuleEnv A B C D E F Fin.elim0)).1 = 1 := by rw [e3]; exact hC1
  have hEnvL : IsLayer12Like M.toUniverseModel (ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x
      (origRuleEnv A B C D E F Fin.elim0)) := by rw [e3]; exact hCL
  unfold origSatFormNegRhsF at h ⊢
  rw [notF_eval_canon M.toUniverseModel trPred _ h h x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd (var 5) (var 2) (var 3)
    hvar5 hvar2 hvar3 h x (origRuleEnv A B C D E F Fin.elim0) cEnv hcEnv hEnv1 hEnvL]
  rw [e5, e2, e3, hA, hD]
  constructor
  · intro hneg hsem
    rcases hsem with ⟨P, hP, hT⟩
    refine hneg ⟨M.natEmbed k, M.natEmbed dv, rfl, rfl, k, P, rfl, ?_, hT⟩
    rw [hP]
  · intro hsem hcan
    rcases hcan with ⟨cf, fcv, h1, h2, k', P, hk, hP, hT⟩
    have hk1 : M.natEmbed k = cf := baseObj_injective M.toUniverseModel h1
    have hk2 : k = k' := M.natEmbed_inj (hk1.trans hk)
    have hd1 : M.natEmbed dv = fcv := baseObj_injective M.toUniverseModel h2
    have hP' : dv = origMetaCode P := M.natEmbed_inj (hd1.trans hP)
    refine hsem ⟨P, hP', ?_⟩
    rw [← hk2] at hT
    exact hT
theorem origSatFormImpRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k dv ev : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hD : D = baseObj M.toUniverseModel (M.natEmbed dv))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed ev))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 cd (origSatFormImpRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatFormImpRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ((∃ P : OrigFormula, dv = origMetaCode P ∧ OrigFormTruth hDom useTheta k P C) →
        (∃ Q : OrigFormula, ev = origMetaCode Q ∧ OrigFormTruth hDom useTheta k Q C)) := by
  have hvar5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hvar5 x (origRuleEnv A B C D E F Fin.elim0) = A :=
    formEval_var5_ruleEnv M.toUniverseModel A B C D E F x hvar5
  have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) = D :=
    formEval_var2_ruleEnv M.toUniverseModel A B C D E F x hvar2
  have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) = E :=
    formEval_var1_ruleEnv M.toUniverseModel A B C D E F x hvar1
  have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x (origRuleEnv A B C D E F Fin.elim0) = C :=
    formEval_var3_ruleEnv M.toUniverseModel A B C D E F x hvar3
  have hEnv1 : (ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x
      (origRuleEnv A B C D E F Fin.elim0)).1 = 1 := by rw [e3]; exact hC1
  have hEnvL : IsLayer12Like M.toUniverseModel (ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x
      (origRuleEnv A B C D E F Fin.elim0)) := by rw [e3]; exact hCL
  unfold origSatFormImpRhsF at h ⊢
  rw [impF_eval_canon M.toUniverseModel trPred _ _ h (wf_impF_left h) (wf_impF_right h) x
    (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd (var 5) (var 2) (var 3)
    hvar5 hvar2 hvar3 (wf_impF_left h) x (origRuleEnv A B C D E F Fin.elim0) cEnv hcEnv hEnv1 hEnvL]
  rw [origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd (var 5) (var 1) (var 3)
    hvar5 hvar1 hvar3 (wf_impF_right h) x (origRuleEnv A B C D E F Fin.elim0) cEnv hcEnv hEnv1 hEnvL]
  rw [e5, e2, e1, e3, hA, hD, hE]
  constructor
  · intro himp hsem
    rcases hsem with ⟨P, hP, hT⟩
    rcases himp ⟨M.natEmbed k, M.natEmbed dv, rfl, rfl, k, P, rfl, by rw [hP], hT⟩ with
      ⟨cf, fcv, h1, h2, k', Q, hk, hQ, hTQ⟩
    have hk1 : M.natEmbed k = cf := baseObj_injective M.toUniverseModel h1
    have hk2 : k = k' := M.natEmbed_inj (hk1.trans hk)
    have hQ1 : M.natEmbed ev = fcv := baseObj_injective M.toUniverseModel h2
    have hQ' : ev = origMetaCode Q := M.natEmbed_inj (hQ1.trans hQ)
    subst hk2
    exact ⟨Q, hQ', hTQ⟩
  · intro himp hcan
    rcases hcan with ⟨cf, fcv, h1, h2, k', P, hk, hP, hT⟩
    have hk1 : M.natEmbed k = cf := baseObj_injective M.toUniverseModel h1
    have hk2 : k = k' := M.natEmbed_inj (hk1.trans hk)
    subst hk2
    have hP' : dv = origMetaCode P :=
      M.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans hP)
    rcases himp ⟨P, hP', hT⟩ with ⟨Q, hQ', hTQ⟩
    exact ⟨M.natEmbed k, M.natEmbed ev, rfl, rfl, k, Q, rfl, by rw [hQ'], hTQ⟩

theorem origSatFormMemRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k dv ev : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hD : D = baseObj M.toUniverseModel (M.natEmbed dv))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed ev))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 cd (origSatFormMemRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatFormMemRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (t₁ t₂ : OrigTerm) (v₁ v₂ : M.Carrier),
        dv = origTermCode t₁ ∧ ev = origTermCode t₂ ∧
        OrigTermTruth hDom useTheta k t₁ v₁ C ∧ OrigTermTruth hDom useTheta k t₂ v₂ C ∧
        M.mem v₁ v₂ := by
  have hvar5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hvar5 x (origRuleEnv A B C D E F Fin.elim0) = A :=
    formEval_var5_ruleEnv M.toUniverseModel A B C D E F x hvar5
  have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) = D :=
    formEval_var2_ruleEnv M.toUniverseModel A B C D E F x hvar2
  have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) = E :=
    formEval_var1_ruleEnv M.toUniverseModel A B C D E F x hvar1
  have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x (origRuleEnv A B C D E F Fin.elim0) = C :=
    formEval_var3_ruleEnv M.toUniverseModel A B C D E F x hvar3
  have hvar1_8 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hvar0_8 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  have hl5 : WellScopedChoraTerm 8 (liftTerm 2 (var 5)) = true := wellScoped_liftTerm 2 hvar5
  have hl2 : WellScopedChoraTerm 8 (liftTerm 2 (var 2)) = true := wellScoped_liftTerm 2 hvar2
  have hl3 : WellScopedChoraTerm 8 (liftTerm 2 (var 3)) = true := wellScoped_liftTerm 2 hvar3
  have hl1 : WellScopedChoraTerm 8 (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 hvar1
  unfold origSatFormMemRhsF at h ⊢
  have hb := wf_existsF_body h
  have hb2 := wf_existsF_body hb
  have hbase1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hbase0W := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hts1W := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hts2W := wf_andF_left hr3
  have hmemW := wf_andF_right hr3
  rw [existsF_eval_canon M.toUniverseModel trPred _ h hb x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hb hb2 x
      (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv y0 (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0))
    have henv8 : env8 = choraPushEnv y0 (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) := rfl
    rw [← henv8] at hy0
    have y1e : ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8 = y1 := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel y0 x
        (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) hvar1_8]
      exact choraEvalTerm_var_zero M.toUniverseModel y1 x _ _
    have y0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8 = y0 :=
      choraEvalTerm_var_zero M.toUniverseModel y0 x _ hvar0_8
    have e5' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M.toUniverseModel (var 5) hl5 y0 y1 x _ hvar5, e5]
    have e2' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M.toUniverseModel (var 2) hl2 y0 y1 x _ hvar2, e2]
    have e3' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M.toUniverseModel (var 3) hl3 y0 y1 x _ hvar3, e3]
    have e1' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M.toUniverseModel (var 1) hl1 y0 y1 x _ hvar1, e1]
    have hEnv1 : (ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8).1 = 1 := by
      rw [e3']; exact hC1
    have hEnvL : IsLayer12Like M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8) := by
      rw [e3']; exact hCL
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hb2 hbase1W hr1 x env8 cEnv] at hy0
    rcases hy0 with ⟨hb1E, hr1E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hbase0W hr2 x env8 cEnv] at hr1E
    rcases hr1E with ⟨hb0E, hr2E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr2 hts1W hr3 x env8 cEnv] at hr2E
    rcases hr2E with ⟨ht1E, hr3E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hts2W hmemW x env8 cEnv] at hr3E
    rcases hr3E with ⟨ht2E, hmemE⟩
    have hb1 : (ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8).1 = 0 :=
      (formBaseF_eval_cd M.toUniverseModel trPred (var 1) hvar1_8 hbase1W x env8 cEnv).1 hb1E
    have hb0 : (ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8).1 = 0 :=
      (formBaseF_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hbase0W x env8 cEnv).1 hb0E
    rw [y1e] at hb1
    rw [y0e] at hb0
    rcases exists_baseObj_of_zero hb1 with ⟨v₁, hv₁⟩
    rcases exists_baseObj_of_zero hb0 with ⟨v₂, hv₂⟩
    obtain ⟨cf, tcv, vv, h1, h2, h3, k', t₁, hk', htc', hT₁⟩ :=
      (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 2)) (var 1) (liftTerm 2 (var 3))
        hl5 hl2 hvar1_8 hl3 hts1W x env8 cEnv hcEnv hEnv1 hEnvL).1 ht1E
    rw [e5', hA] at h1
    rw [e2', hD] at h2
    rw [e3'] at hT₁
    have hk2 : k = k' := M.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hdv : dv = origTermCode t₁ :=
      M.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans htc')
    have hvv : vv = v₁ := baseObj_injective M.toUniverseModel (h3.symm.trans hv₁)
    have hT1 : OrigTermTruth hDom useTheta k t₁ v₁ C := by subst hk2; rw [hvv] at hT₁; exact hT₁
    obtain ⟨cf, tcv, vv, h1, h2, h3, k', t₂, hk', htc', hT₂⟩ :=
      (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 1)) (var 0) (liftTerm 2 (var 3))
        hl5 hl1 hvar0_8 hl3 hts2W x env8 cEnv hcEnv hEnv1 hEnvL).1 ht2E
    rw [e5', hA] at h1
    rw [e1', hE] at h2
    rw [e3'] at hT₂
    have hk2 : k = k' := M.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hev : ev = origTermCode t₂ :=
      M.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans htc')
    have hvv : vv = v₂ := baseObj_injective M.toUniverseModel (h3.symm.trans hv₂)
    have hT2 : OrigTermTruth hDom useTheta k t₂ v₂ C := by subst hk2; rw [hvv] at hT₂; exact hT₂
    have hmem : M.mem v₁ v₂ := by
      have hm := (formMemF_eval_cd M.toUniverseModel trPred (var 1) (var 0) hvar1_8 hvar0_8
        hmemW x env8 cEnv).1 hmemE
      rw [y1e, y0e, hv₁, hv₂] at hm
      exact (higherMem_base M.toUniverseModel v₁ v₂).1 hm
    exact ⟨t₁, t₂, v₁, v₂, hdv, hev, hT1, hT2, hmem⟩
  · rintro ⟨t₁, t₂, v₁, v₂, hdv, hev, hT1, hT2, hmem⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv (baseObj M.toUniverseModel v₂)
        (choraPushEnv (baseObj M.toUniverseModel v₁) (origRuleEnv A B C D E F Fin.elim0))
    have henv8 : env8 = choraPushEnv (baseObj M.toUniverseModel v₂)
        (choraPushEnv (baseObj M.toUniverseModel v₁) (origRuleEnv A B C D E F Fin.elim0)) := rfl
    refine ⟨baseObj M.toUniverseModel v₁, ?_⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hb hb2 x
      (choraPushEnv (baseObj M.toUniverseModel v₁) (origRuleEnv A B C D E F Fin.elim0)) cEnv]
    refine ⟨baseObj M.toUniverseModel v₂, ?_⟩
    rw [← henv8]
    have y1e : ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8 =
        baseObj M.toUniverseModel v₁ := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel (baseObj M.toUniverseModel v₂) x
        (choraPushEnv (baseObj M.toUniverseModel v₁) (origRuleEnv A B C D E F Fin.elim0)) hvar1_8]
      exact choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel v₁) x _ _
    have y0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8 =
        baseObj M.toUniverseModel v₂ :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel v₂) x _ hvar0_8
    have e5' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M.toUniverseModel (var 5) hl5 _ _ x _ hvar5, e5]
    have e2' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M.toUniverseModel (var 2) hl2 _ _ x _ hvar2, e2]
    have e3' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M.toUniverseModel (var 3) hl3 _ _ x _ hvar3, e3]
    have e1' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M.toUniverseModel (var 1) hl1 _ _ x _ hvar1, e1]
    have hEnv1 : (ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8).1 = 1 := by
      rw [e3']; exact hC1
    have hEnvL : IsLayer12Like M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8) := by
      rw [e3']; exact hCL
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hb2 hbase1W hr1 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M.toUniverseModel trPred (var 1) hvar1_8 hbase1W x env8 cEnv).2
        (by rw [y1e]; rfl)
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hbase0W hr2 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hbase0W x env8 cEnv).2
        (by rw [y0e]; rfl)
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr2 hts1W hr3 x env8 cEnv]
    constructor
    · refine (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 2)) (var 1) (liftTerm 2 (var 3))
        hl5 hl2 hvar1_8 hl3 hts1W x env8 cEnv hcEnv hEnv1 hEnvL).2 ?_
      refine ⟨M.natEmbed k, M.natEmbed dv, v₁, ?_, ?_, y1e, k, t₁, rfl, ?_, hT1⟩
      · rw [e5', hA]
      · rw [e2', hD]
      · rw [hdv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hts2W hmemW x env8 cEnv]
    constructor
    · refine (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 1)) (var 0) (liftTerm 2 (var 3))
        hl5 hl1 hvar0_8 hl3 hts2W x env8 cEnv hcEnv hEnv1 hEnvL).2 ?_
      refine ⟨M.natEmbed k, M.natEmbed ev, v₂, ?_, ?_, y0e, k, t₂, rfl, ?_, hT2⟩
      · rw [e5', hA]
      · rw [e1', hE]
      · rw [hev]
    · refine (formMemF_eval_cd M.toUniverseModel trPred (var 1) (var 0) hvar1_8 hvar0_8
        hmemW x env8 cEnv).2 ?_
      rw [y1e, y0e]
      exact (higherMem_base M.toUniverseModel v₁ v₂).2 hmem
