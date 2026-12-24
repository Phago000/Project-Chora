/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefValidRule2

/-!
# Object-language normality of Cantor normal forms

The closure rules and their rule-evaluation lemmas live in
`CNFOrdDefValidBase` and `CNFOrdDefValidRule2`; this module contains the
exact evaluation of `preCnfValidF`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

theorem preCnfValidBodyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfValidBodyF S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfValidBodyF S) h pt env cEnv ↔
      PreCnfValidClosed M (ChoraEvalTerm M S hS pt env) := by
  have hbody : WellScopedChora d 0
      (andF (preCnfValidRule0F S) (andF (preCnfValidRule1F S) (preCnfValidRule2F S))) = true := by
    simpa only [preCnfValidBodyF] using h
  have h0 := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have h1 := wf_andF_left hrest
  have h2 := wf_andF_right hrest
  rw [choraEvalWith_proof_irrel M trPred (preCnfValidBodyF S) h hbody]
  simp only [preCnfValidBodyF, andF_eval M trPred]
  unfold PreCnfValidClosed
  have e0 := preCnfValidRule0F_eval M trPred S hS h0 pt env cEnv
  have e1 := preCnfValidRule1F_eval M trPred S hS h1 pt env cEnv
  have e2 := preCnfValidRule2F_eval M trPred S hS h2 pt env cEnv
  constructor
  · rintro ⟨a0, a1, a2⟩
    exact ⟨e0.1 a0, e1.1 a1, e2.1 a2⟩
  · rintro ⟨b0, b1, b2⟩
    exact ⟨e0.2 b0, e1.2 b1, e2.2 b2⟩

private theorem preCnf_isNF_add_iff (a b : PreCNF) :
    (PreCNF.add a b).IsNF = true ↔
      a.IsNF = true ∧ b.IsNF = true ∧ PreCNF.headLe a b = true := by
  simp [PreCNF.IsNF, Bool.and_eq_true, and_assoc]

private def preCnfValidGoodS (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun z : M.Carrier =>
    ∃ xv : ℕ, z = M.natEmbed xv ∧ (PreCNF.decode xv).valid = true⟩⟩

private theorem mem_preCnfValidGoodS (M : UniverseModel.{u}) (p : ℕ) :
    higherMem M (baseObj M (M.natEmbed p)) (preCnfValidGoodS M) ↔
      ∃ xv : ℕ, p = xv ∧ (PreCNF.decode xv).valid = true := by
  simp [preCnfValidGoodS, baseObj, higherMem, M.natEmbed_inj.eq_iff]

private theorem preCnfValidGoodS_closed (M : UniverseModel.{u}) :
    PreCnfValidClosed M (preCnfValidGoodS M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mem_preCnfValidGoodS]
    refine ⟨0, ?_, ?_⟩
    · simp [hz]
    · rfl
  · intro a z0 x hz hx hma
    rw [mem_preCnfValidGoodS] at hma ⊢
    rcases hma with ⟨av, hav, hval⟩
    subst av
    subst hz
    refine ⟨x, rfl, ?_⟩
    have hdx := decode_add_of_code hx.symm
    have hd0 : PreCNF.decode 0 = PreCNF.zero := rfl
    rw [PreCNF.valid] at hval
    rw [PreCNF.valid, hdx, PreCNF.IsNF]
    simp [PreCNF.IsNF, PreCNF.headLe, hval, hd0]
  · intro a b c d x hx hb hnot hma hmb
    rw [mem_preCnfValidGoodS] at hma hmb ⊢
    rcases hma with ⟨av, hav, hvala⟩
    rcases hmb with ⟨bv, hbv, hvalb⟩
    subst av
    subst bv
    refine ⟨x, rfl, ?_⟩
    have hdx := decode_add_of_code hx.symm
    have hdb := decode_add_of_code hb.symm
    have hnotlt : (PreCNF.decode a).lt (PreCNF.decode c) = false := by
      by_cases h : (PreCNF.decode a).lt (PreCNF.decode c) = true
      · exact absurd h hnot
      · simpa using h
    have hhead : PreCNF.headLe (PreCNF.decode a) (PreCNF.decode b) = true := by
      rw [hdb]
      simp [PreCNF.headLe, PreCNF.le, hnotlt]
    rw [PreCNF.valid] at hvala hvalb
    rw [PreCNF.valid, hdx, PreCNF.IsNF]
    simp [PreCNF.IsNF, hvala, hvalb, hhead]

private theorem preCnfValid_closed_mem (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : PreCnfValidClosed M S) :
    ∀ t : PreCNF, t.valid = true →
      higherMem M (baseObj M (M.natEmbed t.encode)) S := by
  intro t
  induction t with
  | zero =>
      intro _
      have h := hS.1 0 rfl
      simpa [PreCNF.encode] using h
  | add a b iha ihb =>
      intro hvalid
      rw [PreCNF.valid] at hvalid
      rcases (preCnf_isNF_add_iff a b).1 hvalid with ⟨haNF, hbNF, hhead⟩
      have hma := iha (by simpa [PreCNF.valid] using haNF)
      have hmb := ihb (by simpa [PreCNF.valid] using hbNF)
      cases b with
      | zero =>
          have hx : 1 + Nat.pair a.encode 0 = (PreCNF.add a PreCNF.zero).encode := by
            simp [PreCNF.encode]
            omega
          exact hS.2.1 a.encode 0 (PreCNF.add a PreCNF.zero).encode rfl hx hma
      | add c d =>
          have hle : PreCNF.le c a = true := by
            simpa [PreCNF.headLe] using hhead
          have hnot_lt : ¬ PreCNF.lt a c = true := by
            intro hlt
            have hfalse : PreCNF.le c a = false := by simp [PreCNF.le, hlt]
            rw [hfalse] at hle
            contradiction
          have hnot : ¬ (PreCNF.decode a.encode).lt (PreCNF.decode c.encode) = true := by
            simpa [PreCNF.decode_encode] using hnot_lt
          have hx : 1 + Nat.pair a.encode (PreCNF.add c d).encode =
              (PreCNF.add a (PreCNF.add c d)).encode := by
            simp [PreCNF.encode]
            omega
          have hbcode : 1 + Nat.pair c.encode d.encode = (PreCNF.add c d).encode := by
            simp [PreCNF.encode]
            omega
          exact hS.2.2 a.encode (PreCNF.add c d).encode c.encode d.encode
            (PreCNF.add a (PreCNF.add c d)).encode hx hbcode hnot hma hmb

private theorem preCnfValid_closed_mem_nat (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : PreCnfValidClosed M S) (xv : ℕ)
    (hv : (PreCNF.decode xv).valid = true) :
    higherMem M (baseObj M (M.natEmbed xv)) S := by
  have h := preCnfValid_closed_mem M S hS (PreCNF.decode xv) hv
  simpa [PreCNF.encode_decode] using h

theorem preCnfValidF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (x : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
    (h : WellScopedChora d 0 (preCnfValidF x) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfValidF x) h pt env cEnv ↔
      ∃ xv : ℕ, ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv) ∧
        (PreCNF.decode xv).valid = true := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF x) (forallF (impF (preCnfValidBodyF (var 0))
        (.m (liftTerm 1 x) (var 0))))) = true := by
    simpa only [preCnfValidF] using h
  have hstdxScope : WellScopedChora d 0 (stdNatF x) = true := wf_andF_left hcan
  have hF := wf_andF_right hcan
  have hImp := wf_forallF_body hF
  have hBodyScope := wf_impF_left hImp
  have hTargScope := wf_impF_right hImp
  have hSscope : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [choraEvalWith_proof_irrel M trPred (preCnfValidF x) h hcan pt env cEnv]
  delta preCnfValidF
  simp only [andF_eval M trPred]
  constructor
  · rintro ⟨hstd, hfor⟩
    rcases (stdNatF_eval_auto M trPred x hstdxScope pt env cEnv).1 hstd with ⟨xv, hxv0⟩
    have hxv : ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv) := by
      simpa [choraEvalTerm_proof_irrel M d x _ hx] using hxv0
    refine ⟨xv, hxv, ?_⟩
    have hforall := (forallF_eval_canon2 M trPred _ hF hImp pt env cEnv).1 hfor
    have hImpG := hforall (preCnfValidGoodS M)
    rw [impF_eval M trPred] at hImpG
    have hBodyEval : ChoraEvalWith M trPred (preCnfValidBodyF (var 0)) hBodyScope
        pt (choraPushEnv (preCnfValidGoodS M) env) cEnv := by
      exact (preCnfValidBodyF_eval M trPred (var 0) hSscope hBodyScope pt
        (choraPushEnv (preCnfValidGoodS M) env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero] using preCnfValidGoodS_closed M)
    have hTarg := hImpG hBodyEval
    have hmem : higherMem M (baseObj M (M.natEmbed xv)) (preCnfValidGoodS M) := by
      simpa [ChoraEvalWith, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_var_zero, choraEvalTerm_proof_irrel M d x _ hx, hxv] using hTarg
    rw [mem_preCnfValidGoodS] at hmem
    rcases hmem with ⟨u, hxu, hval⟩
    simpa [hxu] using hval
  · rintro ⟨xv, hxv, hval⟩
    refine ⟨?_, ?_⟩
    · rw [stdNatF_eval_auto M trPred x hstdxScope pt env cEnv]
      exact ⟨xv, by simpa [choraEvalTerm_proof_irrel M d x _ hx] using hxv⟩
    · rw [forallF_eval_canon2 M trPred _ hF hImp]
      intro S
      rw [impF_eval M trPred]
      intro hBodyEval
      have hClosure := (preCnfValidBodyF_eval M trPred (var 0) hSscope hBodyScope pt
        (choraPushEnv S env) cEnv).1 hBodyEval
      have hClosureS : PreCnfValidClosed M S := by
        simpa [choraEvalTerm_var_zero] using hClosure
      have hmem := preCnfValid_closed_mem_nat M S hClosureS xv hval
      simpa [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d x _ hx, hxv] using hmem
