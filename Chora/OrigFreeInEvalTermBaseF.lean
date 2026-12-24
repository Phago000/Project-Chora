/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInDefsF
public import Chora.OrigSyntaxEvalFormF

/-!
# Evaluation of the free-in base gadgets

This module proves the natural-code semantics of the fixed-kind membership
gadget, the sibling syntax guards, and the generic child interface used by the
term/list free-in rules.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Evaluation interface of a recursive free-in child formula. -/
def OrigFreeInChildEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop) : Prop :=
  ∀ {e : ℕ} (t kk g : ChoraTerm) (ht : WellScopedChoraTerm e t = true)
    (hkk : WellScopedChoraTerm e kk = true) (hg : WellScopedChoraTerm e g = true)
    (hws : WellScopedChora e 0 (child t kk g) = true)
    (x : HigherObj M.Carrier) (env : Fin e → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv kv : ℕ)
    (_htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (_hkv : ChoraEvalTerm M kk hkk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (_hgv : ChoraEvalTerm M g hg x env = gv),
    ChoraEvalWith M trPred (child t kk g) hws x env cEnv ↔ Q tv kv gv

theorem origFreeInMemNatF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (ck : ℕ)
    (code k G : ChoraTerm) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInMemNatF ck code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv kv : ℕ)
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInMemNatF ck code k G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 ck cv kv))) gv := by
  have hbody := wf_existsF_body h
  have hck := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hcode := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hkey := wf_andF_left hrest2
  have hmem := wf_andF_right hrest2
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc := wellScoped_liftTerm 1 hc
  have hlk := wellScoped_liftTerm 1 hk
  have hlG := wellScoped_liftTerm 1 hG
  unfold origFreeInMemNatF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hckE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hcode hrest2 x _ cEnv] at hrestE
    rcases hrestE with ⟨hcodeE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hkey hmem x _ cEnv] at hrestE
    rcases hrestE with ⟨hkeyE, hmemE⟩
    have hvarE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed ck) :=
      (constNatF_eval M trPred ck (var 0) hck hvar x (choraPushEnv y env) cEnv).1 hckE
    have hyv : y = baseObj M (M.natEmbed ck) := by
      rw [← choraEvalTerm_var_zero M y x env hvar]; exact hvarE
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlc y x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
        baseObj M (M.natEmbed kv) := by
      rw [eval_lift1 M k hlk y x env hk, hke]
    rcases (stdNatF_eval M trPred (liftTerm 1 code) hcode hlc x (choraPushEnv y env)
      cEnv).1 hcodeE with ⟨cv', hcv'⟩
    rcases (stdNatF_eval M trPred (liftTerm 1 k) hkey hlk x (choraPushEnv y env)
      cEnv).1 hkeyE with ⟨kv', hkv'⟩
    have hcvEq : cv' = cv := M.natEmbed_inj (baseObj_injective M (hcv'.symm.trans hlcE))
    have hkvEq : kv' = kv := M.natEmbed_inj (baseObj_injective M (hkv'.symm.trans hlkE))
    subst cv'; subst kv'
    have hm := (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 code) (liftTerm 1 k)
      (liftTerm 1 G) hvar hlc hlk hlG hmem x (choraPushEnv y env) cEnv ck cv kv
      hvarE hlcE hlkE).1 hmemE
    rw [eval_lift1 M G hlG y x env hG, hGv] at hm
    exact hm
  · intro hmemv
    refine ⟨baseObj M (M.natEmbed ck), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hrest x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred ck (var 0) hck hvar x _ cEnv).2
        (choraEvalTerm_var_zero M _ x env hvar)
    rw [andF_eval_canon M trPred _ _ hrest hcode hrest2 x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 code) hcode hlc x (choraPushEnv (baseObj M (M.natEmbed ck)) env) cEnv).2
        ⟨cv, by rw [eval_lift1 M code hlc _ x env hc, hce]⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hkey hmem x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 k) hkey hlk x (choraPushEnv (baseObj M (M.natEmbed ck)) env) cEnv).2
        ⟨kv, by rw [eval_lift1 M k hlk _ x env hk, hke]⟩
    · exact (origSyntaxMemF_eval_nat M trPred (var 0) (liftTerm 1 code) (liftTerm 1 k)
        (liftTerm 1 G) hvar hlc hlk hlG hmem x _ cEnv ck cv kv
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M code hlc _ x env hc, hce])
        (by rw [eval_lift1 M k hlk _ x env hk, hke])).2 (by
          rw [eval_lift1 M G hlG _ x env hG, hGv]; exact hmemv)

theorem origSyntaxGuardZeroF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (ck : ℕ)
    (code : ChoraTerm) (hc : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d 0 (origSyntaxGuardZeroF.{u} ck code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxGuardZeroF.{u} ck code) h x env cEnv ↔
      (ck = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t) ∨
      (ck = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ ts.len = 0) ∨
      (ck = 2 ∧ ∃ P : OrigFormula, cv = origMetaCode P) := by
  have h1 := wf_existsF_body h
  have hbody := wf_existsF_body h1
  have hck := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hzero := wf_andF_left hrest
  have hsyn := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hl2c := wellScoped_liftTerm 2 hc
  unfold origSyntaxGuardZeroF
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨kw, hy⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x (choraPushEnv kw env) cEnv] at hy
    rcases hy with ⟨aw, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hrest x
      (choraPushEnv aw (choraPushEnv kw env)) cEnv] at hy
    rcases hy with ⟨hckE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hzero hsyn x _ cEnv] at hrestE
    rcases hrestE with ⟨hzeroE, hsynE⟩
    have hvar1E : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv aw (choraPushEnv kw env)) = baseObj M (M.natEmbed ck) :=
      (constNatF_eval M trPred ck (var 1) hck hvar1 x _ cEnv).1 hckE
    have hvar0E : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv aw (choraPushEnv kw env)) = baseObj M (M.natEmbed 0) :=
      (constNatF_eval M trPred 0 (var 0) hzero hvar0 x _ cEnv).1 hzeroE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hl2c x
        (choraPushEnv aw (choraPushEnv kw env)) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hl2c aw kw x env hc, hce]
    have hsynR := (origSyntaxF_eval_nat M trPred (var 1) (liftTerm 2 code) (var 0)
      hvar1 hl2c hvar0 hsyn x _ cEnv ck cv 0 hvar1E hlcE hvar0E).1 hsynE
    rcases hsynR with h0 | h1' | h2
    · exact Or.inl ⟨h0.1, h0.2.2⟩
    · rcases h1' with ⟨hkv, ts, hcode, hlen⟩
      exact Or.inr (Or.inl ⟨hkv, ts, hcode, by omega⟩)
    · exact Or.inr (Or.inr ⟨h2.1, h2.2.2⟩)
  · intro hV
    refine ⟨baseObj M (M.natEmbed ck), ?_⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x _ cEnv]
    refine ⟨baseObj M (M.natEmbed 0), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hrest x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred ck (var 1) hck hvar1 x _ cEnv).2 (by
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _)
    rw [andF_eval_canon M trPred _ _ hrest hzero hsyn x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) hzero hvar0 x _ cEnv).2
        (choraEvalTerm_var_zero M _ x _ hvar0)
    · have h1E : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv (baseObj M (M.natEmbed 0))
            (choraPushEnv (baseObj M (M.natEmbed ck)) env)) =
          baseObj M (M.natEmbed ck) := by
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have h0E : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv (baseObj M (M.natEmbed 0))
            (choraPushEnv (baseObj M (M.natEmbed ck)) env)) =
          baseObj M (M.natEmbed 0) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hcE : ChoraEvalTerm M (liftTerm 2 code) hl2c x
          (choraPushEnv (baseObj M (M.natEmbed 0))
            (choraPushEnv (baseObj M (M.natEmbed ck)) env)) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M code hl2c _ _ x env hc, hce]
      have hsynB : (ck = 0 ∧ 0 = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t) ∨
          (ck = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ 0 = ts.len) ∨
          (ck = 2 ∧ 0 = 0 ∧ ∃ P : OrigFormula, cv = origMetaCode P) := by
        rcases hV with ⟨hck0, ht⟩ | ⟨hck1, ts, hcode, hlen⟩ | ⟨hck2, hP⟩
        · exact Or.inl ⟨hck0, rfl, ht⟩
        · exact Or.inr (Or.inl ⟨hck1, ts, hcode, by omega⟩)
        · exact Or.inr (Or.inr ⟨hck2, rfl, hP⟩)
      exact (origSyntaxF_eval_nat M trPred (var 1) (liftTerm 2 code) (var 0)
        hvar1 hl2c hvar0 hsyn x
        (choraPushEnv (baseObj M (M.natEmbed 0))
          (choraPushEnv (baseObj M (M.natEmbed ck)) env)) cEnv ck cv 0
        h1E hcE h0E).2 hsynB

theorem origSyntaxListGuardF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (code arity : ChoraTerm) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true)
    (h : WellScopedChora d 0 (origSyntaxListGuardF.{u} code arity) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv av : ℕ)
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (origSyntaxListGuardF.{u} code arity) h x env cEnv ↔
      ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ av = ts.len := by
  have hbody := wf_existsF_body h
  have hck := wf_andF_left hbody
  have hsyn := wf_andF_right hbody
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc := wellScoped_liftTerm 1 hc
  have hla := wellScoped_liftTerm 1 ha
  unfold origSyntaxListGuardF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hsyn x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hckE, hsynE⟩
    have hvarE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed 1) :=
      (constNatF_eval M trPred 1 (var 0) hck hvar x _ cEnv).1 hckE
    have hyv : y = baseObj M (M.natEmbed 1) := by
      rw [← choraEvalTerm_var_zero M y x env hvar]; exact hvarE
    have hcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlc y x env hc, hce]
    have haE : ChoraEvalTerm M (liftTerm 1 arity) hla x (choraPushEnv y env) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M arity hla y x env ha, hae]
    have hsynR := (origSyntaxF_eval_nat M trPred (var 0) (liftTerm 1 code) (liftTerm 1 arity)
      hvar hlc hla hsyn x (choraPushEnv y env) cEnv 1 cv av hvarE hcE haE).1 hsynE
    rcases hsynR with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · rcases h1 with ⟨_, ts, hcode, hlen⟩; exact ⟨ts, hcode, hlen⟩
    · exact absurd h2.1 (by decide)
  · rintro ⟨ts, hcode, hlen⟩
    refine ⟨baseObj M (M.natEmbed 1), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hck hsyn x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 1 (var 0) hck hvar x _ cEnv).2
        (choraEvalTerm_var_zero M _ x env hvar)
    · have hvarE : ChoraEvalTerm M (var 0) hvar x
          (choraPushEnv (baseObj M (M.natEmbed 1)) env) =
          baseObj M (M.natEmbed 1) :=
        choraEvalTerm_var_zero M _ x env hvar
      have hcE : ChoraEvalTerm M (liftTerm 1 code) hlc x
          (choraPushEnv (baseObj M (M.natEmbed 1)) env) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M code hlc _ x env hc, hce]
      have haE : ChoraEvalTerm M (liftTerm 1 arity) hla x
          (choraPushEnv (baseObj M (M.natEmbed 1)) env) =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M arity hla _ x env ha, hae]
      exact (origSyntaxF_eval_nat M trPred (var 0) (liftTerm 1 code) (liftTerm 1 arity)
        hvar hlc hla hsyn x (choraPushEnv (baseObj M (M.natEmbed 1)) env) cEnv
        1 cv av hvarE hcE haE).2
        (Or.inr (Or.inl ⟨rfl, ts, hcode, hlen⟩))

theorem origFreeInMemNatF_childEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (ck : ℕ) :
    OrigFreeInChildEval M trPred
      (fun t kk g => origFreeInMemNatF ck t kk g)
      (fun tv kv gv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gv) := by
  intro e t kk g ht hkk hg hws x env cEnv tv kv htv hkv gv hgv
  exact origFreeInMemNatF_eval_nat M trPred ck t kk g ht hkk hg hws x env cEnv tv kv htv hkv gv hgv
