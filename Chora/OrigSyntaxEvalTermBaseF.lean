/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermSymF

/-!
# Evaluation of child-validity gadgets of the original-syntax closure

This module proves the natural-code evaluations of `origSyntaxTermChildF`,
`origSyntaxListChildF`, and packages the generic child-evaluation interface.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
theorem origSyntaxTermChildF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c G : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxTermChildF c G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxTermChildF c G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 0 cv 0))) gv := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (constNatF 0 (var 0))
        (origSyntaxMemF (var 0) (liftTerm 1 c) (var 0) (liftTerm 1 G))) = true :=
    wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hmem := wf_andF_right hbody
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  unfold origSyntaxTermChildF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hmem x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hmemE⟩
    have h0E := (constNatF_eval M trPred 0 (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE
    have hyv : y = baseObj M (M.natEmbed 0) := by
      rw [← choraEvalTerm_var_zero M y x env hvar]; exact h0E
    have hvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed 0) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hyv
    have hcE : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hm := (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 c) (var 0) (liftTerm 1 G)
      hvar hlc hvar hlG hmem x (choraPushEnv y env) cEnv 0 cv 0 hvE hcE hvE).1 hmemE
    rw [eval_lift1 M G hlG y x env hG, hGv] at hm
    exact hm
  · intro hmemv
    refine ⟨baseObj M (M.natEmbed 0), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hmem x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) hstd hvar x _ cEnv).2
        (choraEvalTerm_var_zero M _ x env hvar)
    · exact (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 c) (var 0) (liftTerm 1 G)
        hvar hlc hvar hlG hmem x _ cEnv 0 cv 0
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])
        (choraEvalTerm_var_zero M _ x env hvar)).2 (by
          rw [eval_lift1 M G hlG _ x env hG, hGv]; exact hmemv)

theorem origSyntaxListChildF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c len G : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hlen : WellScopedChoraTerm d len = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxListChildF c len G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv lv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hle : ChoraEvalTerm M len hlen x env = baseObj M (M.natEmbed lv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxListChildF c len G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 1 cv lv))) gv := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (constNatF 1 (var 0))
        (origSyntaxMemF (var 0) (liftTerm 1 c) (liftTerm 1 len) (liftTerm 1 G))) = true :=
    wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hmem := wf_andF_right hbody
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  have hll : WellScopedChoraTerm (d + 1) (liftTerm 1 len) = true := wellScoped_liftTerm 1 hlen
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  unfold origSyntaxListChildF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hmem x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hmemE⟩
    have h1E := (constNatF_eval M trPred 1 (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE
    have hyv : y = baseObj M (M.natEmbed 1) := by
      rw [← choraEvalTerm_var_zero M y x env hvar]; exact h1E
    have hvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed 1) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hyv
    have hcE : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hlE : ChoraEvalTerm M (liftTerm 1 len) hll x (choraPushEnv y env) =
        baseObj M (M.natEmbed lv) := by
      rw [eval_lift1 M len hll y x env hlen, hle]
    have hm := (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 c) (liftTerm 1 len)
      (liftTerm 1 G) hvar hlc hll hlG hmem x (choraPushEnv y env) cEnv 1 cv lv hvE hcE hlE).1 hmemE
    rw [eval_lift1 M G hlG y x env hG, hGv] at hm
    exact hm
  · intro hmemv
    refine ⟨baseObj M (M.natEmbed 1), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hmem x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 1 (var 0) hstd hvar x _ cEnv).2
        (choraEvalTerm_var_zero M _ x env hvar)
    · exact (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 c) (liftTerm 1 len)
        (liftTerm 1 G) hvar hlc hll hlG hmem x _ cEnv 1 cv lv
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])
        (by rw [eval_lift1 M len hll _ x env hlen, hle])).2 (by
          rw [eval_lift1 M G hlG _ x env hG, hGv]; exact hmemv)

/-- The generic evaluation interface of a child formula. -/
def origSyntaxChildEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ) : Prop :=
  ∀ {e : ℕ} (t g : ChoraTerm) (ht : WellScopedChoraTerm e t = true)
    (hg : WellScopedChoraTerm e g = true)
    (hws : WellScopedChora e 0 (child t g) = true)
    (x : HigherObj M.Carrier) (env : Fin e → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv : ℕ)
    (_htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (gv : HigherObj M.Carrier) (_hgv : ChoraEvalTerm M g hg x env = gv),
    ChoraEvalWith M trPred (child t g) hws x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 ck tv 0))) gv

theorem origSyntaxTermChildF_childEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    origSyntaxChildEval M trPred origSyntaxTermChildF 0 := by
  intro e t g ht hg hws x env cEnv tv htv gv hgv
  exact origSyntaxTermChildF_eval_nat M trPred t g ht hg hws x env cEnv tv htv gv hgv

/-- Generic evaluation interface of a constructor body. -/
def OrigBodyEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (P : ℕ → ℕ → ℕ → HigherObj M.Carrier → Prop) : Prop :=
  ∀ {e : ℕ} (kind code arity g : ChoraTerm) (hk : WellScopedChoraTerm e kind = true)
    (hc : WellScopedChoraTerm e code = true) (ha : WellScopedChoraTerm e arity = true)
    (hg : WellScopedChoraTerm e g = true)
    (hws : WellScopedChora e 0 (B kind code arity g) = true)
    (x : HigherObj M.Carrier) (env : Fin e → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (_hgv : ChoraEvalTerm M g hg x env = gv),
    ChoraEvalWith M trPred (B kind code arity g) hws x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        P kv cv av gv

theorem origSyntaxNameBodyF_eval_gen {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxNameBodyF.{u} r kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (_hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxNameBodyF.{u} r kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 0 ∧ av = 0 ∧ ∃ iv sv : ℕ, R iv sv ∧ cv = origEncode [sv]) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have harity := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hcode := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hbody := wf_existsF_body hex
  have hstdI := wf_andF_left hbody
  have hsym := wf_andF_right hbody
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlcode : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true :=
    wellScoped_liftTerm 1 hc
  unfold origSyntaxNameBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hbody x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, iw, hbodyE⟩
    have hkEq := (constNatF_eval M trPred 0 kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstdI hsym x (choraPushEnv iw env) cEnv] at hbodyE
    rcases hbodyE with ⟨hstdE, hsymE⟩
    rcases (stdNatF_eval M trPred (var 0) hstdI hvar0 x (choraPushEnv iw env) cEnv).1 hstdE with
      ⟨iv, hivE⟩
    have hivEq : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv iw env) =
        baseObj M (M.natEmbed iv) := hivE
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlcode x (choraPushEnv iw env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlcode iw x env hc, hcvE]
    have hsymR := (origSyntaxSymIdxF_eval_nat r M trPred (var 0) (liftTerm 1 code)
      hvar0 hlcode hsym x (choraPushEnv iw env) cEnv iv cv hivEq hlcE).1 hsymE
    rcases hsymR with ⟨sv, hR, hcvsv⟩
    refine ⟨0, cv, 0, hkEq, hcvE, haEq, rfl, rfl, ⟨iv, sv, hR, hcvsv⟩⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, ⟨iv, sv, hR, hcv⟩⟩
    refine ⟨?_, ?_, ?_, baseObj M (M.natEmbed iv), ?_⟩
    · exact (constNatF_eval M trPred 0 kind hkind hk x env cEnv).2 hkE
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 haE
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · rw [andF_eval_canon M trPred _ _ hbody hstdI hsym x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstdI hvar0 x _ cEnv).2
          ⟨iv, choraEvalTerm_var_zero M _ x env hvar0⟩
      · exact (origSyntaxSymIdxF_eval_nat r M trPred (var 0) (liftTerm 1 code)
          hvar0 hlcode hsym x _ cEnv iv cv
          (choraEvalTerm_var_zero M _ x env hvar0)
          (by rw [eval_lift1 M code hlcode _ x env hc, hcE])).2 ⟨sv, hR, hcv⟩

theorem origSyntaxNilBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (h : WellScopedChora d 0 (origSyntaxNilBodyF kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (_gv : HigherObj M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxNilBodyF kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 1 ∧ av = 0 ∧ cv = 0) := by
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have h3 := wf_andF_right hrest
  unfold origSyntaxNilBodyF
  rw [andF_eval_canon M trPred _ _ h h1 hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest h2 h3 x env cEnv]
  rw [constNatF_eval M trPred 1 kind h1 hk x env cEnv,
    constNatF_eval M trPred 0 arity h2 ha x env cEnv,
    constNatF_eval M trPred 0 code h3 hc x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcE⟩
    exact ⟨1, 0, 0, hkE, hcE, haE, rfl, rfl, rfl⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, rfl⟩
    exact ⟨hkE, haE, hcE⟩
