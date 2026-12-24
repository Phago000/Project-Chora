/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsF

/-!
# Evaluation of the atomic gadgets of the original-syntax closure

This module proves natural-code evaluations for `origSyntaxMemF`, the
singleton-symbol wrappers, the indexed wrappers and the child-validity
gadgets.  The relation predicates `OrigSym*Pred` name the semantic relations
carried by the Wave 0 symbol-code relations.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Named semantic predicates of the Wave 0 symbol relations -/

abbrev OrigSymBotPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymImpPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 1 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymNegPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 2 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymExPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 3 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymLpPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 4 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymRpPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 5 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymConstPred (i s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 6 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
    i = (s + 1).factorization (nthPrime (2 + 1)) ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymVarPred (i s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 7 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 1 ∧
    i = (s + 1).factorization (nthPrime (2 + 1)) ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 0

abbrev OrigSymUnivPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 2 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 1

abbrev OrigSymThetaPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 3 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 1

abbrev OrigSymMemPred (s : ℕ) : Prop :=
  (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 9 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 5 ∧
    (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
    (s + 1).factorization (nthPrime (3 + 1)) = 2

abbrev OrigSymFuncPred (i a s : ℕ) : Prop :=
  (∃ l : List ℕ, l.length = 4 ∧ s = origEncode l) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 4 ∧
    i = (s + 1).factorization (nthPrime (2 + 1)) ∧
    a = (s + 1).factorization (nthPrime (3 + 1))

abbrev OrigSymRelPred (i a s : ℕ) : Prop :=
  (∃ l : List ℕ, l.length = 4 ∧ s = origEncode l) ∧
    (s + 1).factorization (nthPrime (0 + 1)) = 9 ∧
    (s + 1).factorization (nthPrime (1 + 1)) = 6 ∧
    i = (s + 1).factorization (nthPrime (2 + 1)) ∧
    a = (s + 1).factorization (nthPrime (3 + 1))

/-! ## Membership and singleton-symbol evaluations -/

private theorem origSyntaxMemAtom_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (.m u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h x env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu x env) (ChoraEvalTerm M v hv x env) := by
  unfold ChoraEvalWith
  rw [choraEvalTerm_proof_irrel M d u _ hu, choraEvalTerm_proof_irrel M d v _ hv]

theorem origSyntaxMemF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxMemF kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv av : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (origSyntaxMemF kind code arity G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
        (ChoraEvalTerm M G hG x env) := by
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlk : WellScopedChoraTerm (d + 1) (liftTerm 1 kind) = true := wellScoped_liftTerm 1 hk
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true := wellScoped_liftTerm 1 hc
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 arity) = true := wellScoped_liftTerm 1 ha
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  have hcode3 : WellScopedChora (d + 1) 0
      (code3F (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)) = true :=
    code3F_wellScoped hlk hlc hla hvar
  have hmem : WellScopedChora (d + 1) 0 (.m (var 0) (liftTerm 1 G)) = true :=
    memF_wellScoped hvar hlG
  have hbody : WellScopedChora (d + 1) 0
      (andF (code3F (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0))
        (.m (var 0) (liftTerm 1 G))) = true :=
    andF_wellScoped hcode3 hmem
  unfold origSyntaxMemF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hcode3 hmem x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hc3, hm⟩
    rcases (code3F_eval M trPred (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)
      hlk hlc hla hvar hcode3 x (choraPushEnv y env) cEnv).1 hc3 with
      ⟨k', c', a', r', hk', hc', ha', hr', hcode⟩
    have hk'v : k' = kv := M.natEmbed_inj (baseObj_injective M (hk'.symm.trans (by
      rw [eval_lift1 M kind hlk y x env hk, hke])))
    have hc'v : c' = cv := M.natEmbed_inj (baseObj_injective M (hc'.symm.trans (by
      rw [eval_lift1 M code hlc y x env hc, hce])))
    have ha'v : a' = av := M.natEmbed_inj (baseObj_injective M (ha'.symm.trans (by
      rw [eval_lift1 M arity hla y x env ha, hae])))
    have hr'v : r' = code3 kv cv av := by
      rw [← hcode, hk'v, hc'v, ha'v]
    have hyv : y = baseObj M (M.natEmbed (code3 kv cv av)) := by
      rw [← choraEvalTerm_var_zero M y x env hvar, hr', hr'v]
    rw [origSyntaxMemAtom_eval M trPred (var 0) (liftTerm 1 G) hvar hlG hmem x
      (choraPushEnv y env) cEnv] at hm
    rw [choraEvalTerm_var_zero M y x env hvar, eval_lift1 M G hlG y x env hG] at hm
    rwa [hyv] at hm
  · intro hmemv
    refine ⟨baseObj M (M.natEmbed (code3 kv cv av)), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hcode3 hmem x _ cEnv]
    constructor
    · refine (code3F_eval M trPred (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity)
        (var 0) hlk hlc hla hvar hcode3 x _ cEnv).2
        ⟨kv, cv, av, code3 kv cv av, ?_, ?_, ?_, ?_, rfl⟩
      · rw [eval_lift1 M kind hlk _ x env hk, hke]
      · rw [eval_lift1 M code hlc _ x env hc, hce]
      · rw [eval_lift1 M arity hla _ x env ha, hae]
      · exact choraEvalTerm_var_zero M _ x env hvar
    · exact (origSyntaxMemAtom_eval M trPred (var 0) (liftTerm 1 G) hvar hlG hmem x _ cEnv).2 (by
        rw [choraEvalTerm_var_zero M _ x env hvar, eval_lift1 M G hlG _ x env hG]
        exact hmemv)

theorem origSyntaxSymAtF_eval_nat {R : ℕ → Prop} (r : ChoraRel1.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSyntaxSymAtF.{u} r c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymAtF.{u} r c) h x env cEnv ↔
      ∃ sv : ℕ, R sv ∧ cv = origEncode [sv] := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (andF (r.form (var 0))
        (origSeq1SymF.{u} (var 0) (liftTerm 1 c)))) = true := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hr := wf_andF_left hrest
  have hseq := wf_andF_right hrest
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  unfold origSyntaxSymAtF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hr hseq x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrE, hseqE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨sv, hsv⟩
    have hsvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed sv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hsv
    have hR := (r.eval_cd M trPred (var 0) hvar (h := hr) x (choraPushEnv y env) cEnv
      sv hsvE).1 hrE
    have hcL : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hseq' := (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x
      (choraPushEnv y env) cEnv sv cv hsvE hcL).1 hseqE
    exact ⟨sv, hR, hseq'⟩
  · rintro ⟨sv, hR, hcv⟩
    refine ⟨baseObj M (M.natEmbed sv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2
        ⟨sv, choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest hr hseq x _ cEnv]
    constructor
    · exact (r.eval_cd M trPred (var 0) hvar (h := hr) x _ cEnv sv
        (choraEvalTerm_var_zero M _ x env hvar)).2 hR
    · exact (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x _ cEnv
        sv cv (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])).2 hcv

theorem origSyntaxSymIdx2F_eval_nat {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i a c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (ha : WellScopedChoraTerm d a = true) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSyntaxSymIdx2F.{u} r i a c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv av cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymIdx2F.{u} r i a c) h x env cEnv ↔
      ∃ sv : ℕ, R iv av sv ∧ cv = origEncode [sv] := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (liftTerm 1 i)) (andF (stdNatF (liftTerm 1 a))
        (andF (stdNatF (var 0))
          (andF (r.form (liftTerm 1 i) (liftTerm 1 a) (var 0))
            (origSeq1SymF.{u} (var 0) (liftTerm 1 c)))))) = true := wf_existsF_body h
  have hstdI := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hstdA := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hstdV := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hr := wf_andF_left hrest3
  have hseq := wf_andF_right hrest3
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hli : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true := wellScoped_liftTerm 1 hi
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  unfold origSyntaxSymIdx2F
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstdI hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨_, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hstdA hrest2 x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨_, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hstdV hrest3 x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hstdVE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hr hseq x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrE, hseqE⟩
    rcases (stdNatF_eval M trPred (var 0) hstdV hvar x (choraPushEnv y env) cEnv).1 hstdVE with
      ⟨sv, hsv⟩
    have hsvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed sv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hsv
    have hliE : ChoraEvalTerm M (liftTerm 1 i) hli x (choraPushEnv y env) =
        baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M i hli y x env hi, hie]
    have hlaE : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv y env) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M a hla y x env ha, hae]
    have hR := (r.eval_cd M trPred (liftTerm 1 i) (liftTerm 1 a) (var 0) hli hla hvar
      (h := hr) x (choraPushEnv y env) cEnv iv av sv hliE hlaE hsvE).1 hrE
    have hcL : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hseq' := (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x
      (choraPushEnv y env) cEnv sv cv hsvE hcL).1 hseqE
    exact ⟨sv, hR, hseq'⟩
  · rintro ⟨sv, hR, hcv⟩
    refine ⟨baseObj M (M.natEmbed sv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstdI hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 i) hstdI hli x _ cEnv).2
        ⟨iv, by rw [eval_lift1 M i hli _ x env hi, hie]⟩
    rw [andF_eval_canon M trPred _ _ hrest hstdA hrest2 x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 a) hstdA hla x _ cEnv).2
        ⟨av, by rw [eval_lift1 M a hla _ x env ha, hae]⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hstdV hrest3 x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstdV hvar x _ cEnv).2
        ⟨sv, choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hr hseq x _ cEnv]
    constructor
    · exact (r.eval_cd M trPred (liftTerm 1 i) (liftTerm 1 a) (var 0) hli hla hvar
        (h := hr) x _ cEnv iv av sv
        (by rw [eval_lift1 M i hli _ x env hi, hie])
        (by rw [eval_lift1 M a hla _ x env ha, hae])
        (choraEvalTerm_var_zero M _ x env hvar)).2 hR
    · exact (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x _ cEnv
        sv cv (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])).2 hcv


theorem origSyntaxSymIdxF_eval_nat {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSyntaxSymIdxF.{u} r i c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymIdxF.{u} r i c) h x env cEnv ↔
      ∃ sv : ℕ, R iv sv ∧ cv = origEncode [sv] := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (liftTerm 1 i)) (andF (stdNatF (var 0))
        (andF (r.form (liftTerm 1 i) (var 0))
          (origSeq1SymF.{u} (var 0) (liftTerm 1 c))))) = true := wf_existsF_body h
  have hstdI := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hstdV := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hr := wf_andF_left hrest2
  have hseq := wf_andF_right hrest2
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hli : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true := wellScoped_liftTerm 1 hi
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  unfold origSyntaxSymIdxF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstdI hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨_, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hstdV hrest2 x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hstdVE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hr hseq x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrE, hseqE⟩
    rcases (stdNatF_eval M trPred (var 0) hstdV hvar x (choraPushEnv y env) cEnv).1 hstdVE with
      ⟨sv, hsv⟩
    have hsvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed sv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hsv
    have hliE : ChoraEvalTerm M (liftTerm 1 i) hli x (choraPushEnv y env) =
        baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M i hli y x env hi, hie]
    have hR := (r.eval_cd M trPred (liftTerm 1 i) (var 0) hli hvar (h := hr) x
      (choraPushEnv y env) cEnv iv sv hliE hsvE).1 hrE
    have hcL : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hseq' := (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x
      (choraPushEnv y env) cEnv sv cv hsvE hcL).1 hseqE
    exact ⟨sv, hR, hseq'⟩
  · rintro ⟨sv, hR, hcv⟩
    refine ⟨baseObj M (M.natEmbed sv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstdI hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 i) hstdI hli x _ cEnv).2
        ⟨iv, by rw [eval_lift1 M i hli _ x env hi, hie]⟩
    rw [andF_eval_canon M trPred _ _ hrest hstdV hrest2 x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstdV hvar x _ cEnv).2
        ⟨sv, choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hr hseq x _ cEnv]
    constructor
    · exact (r.eval_cd M trPred (liftTerm 1 i) (var 0) hli hvar (h := hr) x _ cEnv
        iv sv (by rw [eval_lift1 M i hli _ x env hi, hie])
        (choraEvalTerm_var_zero M _ x env hvar)).2 hR
    · exact (origSeq1SymF_eval_nat M trPred (var 0) (liftTerm 1 c) hvar hlc hseq x _ cEnv
        sv cv (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])).2 hcv
