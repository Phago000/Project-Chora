/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefAux

/-!
# Object-language internal order and normality for Cantor normal forms

The comparison rules live in the auxiliary module `CNFOrdDefAux`; this module
adds the least-closed relation formula, its exact evaluation, the normality
formula and the final internal order `cnfLtF`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

theorem preCnfLtF_wellScoped {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true) (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (preCnfLtF x y) = true := by
  unfold preCnfLtF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply andF_wellScoped
  · exact stdNatF_wellScoped hy
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact preCnfLtBodyF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact natPairF_wellScoped (wellScoped_liftTerm 2 hx) (wellScoped_liftTerm 2 hy)
        (wellScoped_var (d := d + 2) (by omega))
    · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))

theorem preCnfLtF_noTr (x y : ChoraTerm) : noTr (preCnfLtF x y) = true := by
  simp [preCnfLtF, andF, forallF, impF, existsF, noTr, stdNatF_noTr,
    natPairF_noTr, preCnfLtBodyF, preCnfLtRule1F_noTr, preCnfLtRule2F_noTr,
    preCnfLtRule3F_noTr]

theorem preCnfLtF_len_le (x y : ChoraTerm) :
    (preCnfLtF x y).len ≤
      1000000000 * ((encodeChoraTerm x).length + (encodeChoraTerm y).length) +
        1000000000 := by
  have hx := stdNatF_len_le x
  have hy := stdNatF_len_le y
  have hb := preCnfLtBodyF_len_le (var 0)
  have hp := natPairF_len_le (liftTerm 2 x) (liftTerm 2 y) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hlx := liftTerm_len_le 2 x
  have hly := liftTerm_len_le 2 y
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [preCnfLtF, andF_len, forallF_len, impF_len, existsF_len, hb]
  omega

private theorem preCnfLtInner_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (x y : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) (S : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 1) 0
      (existsF (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
        (.m (var 0) (var 1)))) = true)
    (pt : HigherObj M.Carrier) (xv yv : ℕ)
    (hxv : ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv))
    (hyv : ChoraEvalTerm M y hy pt env = baseObj M (M.natEmbed yv)) :
    ChoraEvalWith M trPred
      (existsF (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
        (.m (var 0) (var 1)))) h pt (choraPushEnv S env) cEnv ↔
      ∃ p : ℕ, Nat.pair xv yv = p ∧ higherMem M (baseObj M (M.natEmbed p)) S := by
  have hand : WellScopedChora (d + 2) 0
      (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
        (.m (var 0) (var 1))) = true := h
  simp only [existsF_eval M trPred]
  change (∃ y_1 : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
      (.m (var 0) (var 1))) hand pt
      (choraPushEnv y_1 (choraPushEnv S env)) cEnv) ↔ _
  simp only [andF_eval M trPred,
    natPairF_eval M trPred (liftTerm 2 x) (liftTerm 2 y) (var 0)
      (wellScoped_liftTerm 2 hx) (wellScoped_liftTerm 2 hy)
      (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, hxv, hyv]
  constructor
  · rintro ⟨y1, ⟨m, n, q, hm, hn, hy1, hpair⟩, hmem⟩
    have hm' : m = xv := M.natEmbed_inj (baseObj_injective M hm.symm)
    have hn' : n = yv := M.natEmbed_inj (baseObj_injective M hn.symm)
    subst hm'
    subst hn'
    refine ⟨q, hpair, ?_⟩
    rw [← hy1]
    exact hmem
  · rintro ⟨p, hpair, hmem⟩
    refine ⟨baseObj M (M.natEmbed p),
      ⟨xv, yv, p, rfl, rfl, rfl, hpair⟩, hmem⟩

private theorem preCnfLtBodyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfLtBodyF S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfLtBodyF S) h pt env cEnv ↔
      PreCnfLtClosed M (ChoraEvalTerm M S hS pt env) := by
  have hbody : WellScopedChora d 0
      (andF (preCnfLtRule1F S) (andF (preCnfLtRule2F S) (preCnfLtRule3F S))) = true := by
    simpa only [preCnfLtBodyF] using h
  have h1 := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have h2 := wf_andF_left hrest
  have h3 := wf_andF_right hrest
  rw [choraEvalWith_proof_irrel M trPred (preCnfLtBodyF S) h hbody]
  simp only [preCnfLtBodyF, andF_eval M trPred]
  unfold PreCnfLtClosed
  have e1 := preCnfLtRule1F_eval M trPred S hS h1 pt env cEnv
  have e2 := preCnfLtRule2F_eval M trPred S hS h2 pt env cEnv
  have e3 := preCnfLtRule3F_eval M trPred S hS h3 pt env cEnv
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨e1.1 a1, e2.1 a2, e3.1 a3⟩
  · rintro ⟨b1, b2, b3⟩
    exact ⟨e1.2 b1, e2.2 b2, e3.2 b3⟩

private theorem preCnf_cmp_eq_iff : ∀ {x y : PreCNF},
    PreCNF.cmp x y = .eq → x = y
  | PreCNF.zero, PreCNF.zero, _ => rfl
  | PreCNF.zero, PreCNF.add _ _, h => by simp [PreCNF.cmp] at h
  | PreCNF.add _ _, PreCNF.zero, h => by simp [PreCNF.cmp] at h
  | PreCNF.add a b, PreCNF.add c d, h => by
      simp only [PreCNF.cmp] at h
      cases h1 : PreCNF.cmp a c with
      | lt => rw [h1] at h; simp at h
      | gt => rw [h1] at h; simp at h
      | eq =>
          rw [h1] at h
          simp only at h
          rw [preCnf_cmp_eq_iff h1, preCnf_cmp_eq_iff h]

private theorem preCnf_size_pos (x : PreCNF) : 0 < x.size := by
  cases x <;> simp [PreCNF.size]

private def preCnfLtGoodS (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun z : M.Carrier =>
    ∃ xv yv : ℕ, z = M.natEmbed (Nat.pair xv yv) ∧
      (PreCNF.decode xv).lt (PreCNF.decode yv) = true⟩⟩

private theorem mem_preCnfLtGoodS (M : UniverseModel.{u}) (p : ℕ) :
    higherMem M (baseObj M (M.natEmbed p)) (preCnfLtGoodS M) ↔
      ∃ xv yv : ℕ, p = Nat.pair xv yv ∧
        (PreCNF.decode xv).lt (PreCNF.decode yv) = true := by
  simp [preCnfLtGoodS, baseObj, higherMem, M.natEmbed_inj.eq_iff]

theorem decode_add_of_code {a b xv : ℕ}
    (h : xv = 1 + Nat.pair a b) :
    PreCNF.decode xv = PreCNF.add (PreCNF.decode a) (PreCNF.decode b) := by
  apply PreCNF.encode_injective
  rw [PreCNF.encode_decode]
  simp [PreCNF.encode, h, PreCNF.encode_decode]
  omega

private theorem preCnf_zero_lt_of_pos {n : ℕ} (hn : 0 < n) :
    (PreCNF.decode 0).lt (PreCNF.decode n) = true := by
  have hd0 : PreCNF.decode 0 = PreCNF.zero := rfl
  have hdec : (PreCNF.decode n).encode = n := PreCNF.encode_decode n
  rw [hd0]
  cases h : PreCNF.decode n with
  | zero =>
      exfalso
      rw [h] at hdec
      simp only [PreCNF.encode] at hdec
      omega
  | add a b => simp [PreCNF.lt, PreCNF.cmp]

private theorem preCnfLtGoodS_closed (M : UniverseModel.{u}) :
    PreCnfLtClosed M (preCnfLtGoodS M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z y y' p hz hy hp
    rw [mem_preCnfLtGoodS]
    refine ⟨z, y, hp.symm, ?_⟩
    subst hz
    exact preCnf_zero_lt_of_pos (n := y) (by omega)
  · intro a b₁ b₂ xv yv p₀ p hx hy hp₀ hmem hp
    rw [mem_preCnfLtGoodS] at hmem ⊢
    rcases hmem with ⟨u, v, huv, huvlt⟩
    have hu : b₁ = u := (Nat.pair_eq_pair.mp (hp₀.trans huv)).1
    have hv : b₂ = v := (Nat.pair_eq_pair.mp (hp₀.trans huv)).2
    subst u
    subst v
    refine ⟨xv, yv, hp.symm, ?_⟩
    have hdx := decode_add_of_code hx.symm
    have hdy := decode_add_of_code hy.symm
    rw [hdx, hdy]
    simpa [PreCNF.lt, PreCNF.cmp, PreCNF.cmp_self_aux] using huvlt
  · intro a₁ b₁ a₂ b₂ xv yv p₀ p hx hy hp₀ hmem hp
    rw [mem_preCnfLtGoodS] at hmem ⊢
    rcases hmem with ⟨u, v, huv, huvlt⟩
    have hu : a₁ = u := (Nat.pair_eq_pair.mp (hp₀.trans huv)).1
    have hv : a₂ = v := (Nat.pair_eq_pair.mp (hp₀.trans huv)).2
    subst u
    subst v
    refine ⟨xv, yv, hp.symm, ?_⟩
    have hdx := decode_add_of_code hx.symm
    have hdy := decode_add_of_code hy.symm
    rw [hdx, hdy]
    have hc : PreCNF.cmp (PreCNF.decode a₁) (PreCNF.decode a₂) = .lt := by
      simpa [PreCNF.lt] using huvlt
    simp [PreCNF.lt, PreCNF.cmp, hc]

private theorem preCnfLt_closed_mem (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : PreCnfLtClosed M S) :
    ∀ (xv yv : ℕ), (PreCNF.decode xv).lt (PreCNF.decode yv) = true →
      higherMem M (baseObj M (M.natEmbed (Nat.pair xv yv))) S := by
  have hmain : ∀ n (xv yv : ℕ),
      PreCNF.size (PreCNF.decode xv) + PreCNF.size (PreCNF.decode yv) ≤ n →
      (PreCNF.decode xv).lt (PreCNF.decode yv) = true →
      higherMem M (baseObj M (M.natEmbed (Nat.pair xv yv))) S := by
    intro n
    induction n with
    | zero =>
        intro xv yv hle _hlt
        have hx := preCnf_size_pos (PreCNF.decode xv)
        have hy := preCnf_size_pos (PreCNF.decode yv)
        omega
    | succ n ih =>
        intro xv yv hle hlt
        cases hdx : PreCNF.decode xv with
        | zero =>
            cases hdy : PreCNF.decode yv with
            | zero =>
                rw [hdx, hdy] at hlt
                simp [PreCNF.lt, PreCNF.cmp] at hlt
            | add c d =>
                have hxv : xv = 0 := by
                  have e := PreCNF.encode_decode xv
                  rw [hdx] at e
                  simpa [PreCNF.encode] using e.symm
                have hyv : yv = Nat.pair c.encode d.encode + 1 := by
                  have e := PreCNF.encode_decode yv
                  rw [hdy] at e
                  simpa [PreCNF.encode] using e.symm
                have hm := hS.1 0 yv (Nat.pair c.encode d.encode)
                  (Nat.pair 0 yv) rfl hyv rfl
                simpa [hxv] using hm
        | add a b =>
            cases hdy : PreCNF.decode yv with
            | zero =>
                rw [hdx, hdy] at hlt
                simp [PreCNF.lt, PreCNF.cmp] at hlt
            | add c d =>
                have hxv_add : xv = Nat.pair a.encode b.encode + 1 := by
                  have e := PreCNF.encode_decode xv
                  rw [hdx] at e
                  simpa [PreCNF.encode] using e.symm
                have hyv_add : yv = Nat.pair c.encode d.encode + 1 := by
                  have e := PreCNF.encode_decode yv
                  rw [hdy] at e
                  simpa [PreCNF.encode] using e.symm
                have hxvcode : 1 + Nat.pair a.encode b.encode = xv := by omega
                have hyvcode : 1 + Nat.pair c.encode d.encode = yv := by omega
                have hsizes : PreCNF.size a + PreCNF.size c ≤ n := by
                  have hb := preCnf_size_pos b
                  have hd := preCnf_size_pos d
                  rw [hdx, hdy] at hle
                  simp only [PreCNF.size] at hle
                  omega
                cases hcmp : PreCNF.cmp a c with
                | lt =>
                    have hac : (PreCNF.decode a.encode).lt (PreCNF.decode c.encode) = true := by
                      simpa [PreCNF.decode_encode] using
                        (by simp [PreCNF.lt, hcmp] : a.lt c = true)
                    have ihmem := ih a.encode c.encode
                      (by simpa [PreCNF.decode_encode] using hsizes) hac
                    exact hS.2.2 a.encode b.encode c.encode d.encode xv yv
                      (Nat.pair a.encode c.encode) (Nat.pair xv yv)
                      hxvcode hyvcode rfl ihmem rfl
                | eq =>
                    have hac_eq : a = c := preCnf_cmp_eq_iff hcmp
                    subst c
                    have hlt' := hlt
                    rw [hdx, hdy] at hlt'
                    have hlt_bd : PreCNF.lt b d = true := by
                      simpa [PreCNF.lt, PreCNF.cmp, PreCNF.cmp_self_aux a] using hlt'
                    have hsizes2 : PreCNF.size b + PreCNF.size d ≤ n := by
                      have hb := preCnf_size_pos a
                      rw [hdx, hdy] at hle
                      simp only [PreCNF.size] at hle
                      omega
                    have hlt_bd' : (PreCNF.decode b.encode).lt (PreCNF.decode d.encode) = true := by
                      simpa [PreCNF.decode_encode] using hlt_bd
                    have ihmem := ih b.encode d.encode
                      (by simpa [PreCNF.decode_encode] using hsizes2) hlt_bd'
                    exact hS.2.1 a.encode b.encode d.encode xv yv
                      (Nat.pair b.encode d.encode) (Nat.pair xv yv)
                      hxvcode hyvcode rfl ihmem rfl
                | gt =>
                    rw [hdx, hdy] at hlt
                    simp [PreCNF.lt, PreCNF.cmp, hcmp] at hlt
  intro xv yv hlt
  exact hmain (PreCNF.size (PreCNF.decode xv) + PreCNF.size (PreCNF.decode yv))
    xv yv le_rfl hlt

theorem preCnfLtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (x y : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (preCnfLtF x y) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfLtF x y) h pt env cEnv ↔
      ∃ xv yv : ℕ,
        ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv) ∧
        ChoraEvalTerm M y hy pt env = baseObj M (M.natEmbed yv) ∧
        (PreCNF.decode xv).lt (PreCNF.decode yv) = true := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF x) (andF (stdNatF y)
        (forallF (impF (preCnfLtBodyF (var 0))
          (existsF (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
            (.m (var 0) (var 1)))))))) = true := by
    simpa only [preCnfLtF] using h
  have hstdxScope : WellScopedChora d 0 (stdNatF x) = true := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hstdyScope : WellScopedChora d 0 (stdNatF y) = true := wf_andF_left hrest
  have hF : WellScopedChora d 0
      (forallF (impF (preCnfLtBodyF (var 0))
        (existsF (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
          (.m (var 0) (var 1)))))) = true := wf_andF_right hrest
  have hImp := wf_forallF_body hF
  have hBodyScope := wf_impF_left hImp
  have hInnerScope := wf_impF_right hImp
  have hSscope : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [choraEvalWith_proof_irrel M trPred (preCnfLtF x y) h hcan pt env cEnv]
  delta preCnfLtF
  simp only [andF_eval M trPred]
  constructor
  · rintro ⟨hstdx, hstdy, hfor⟩
    rcases (stdNatF_eval_auto M trPred x hstdxScope pt env cEnv).1 hstdx with ⟨xv, hxv0⟩
    rcases (stdNatF_eval_auto M trPred y hstdyScope pt env cEnv).1 hstdy with ⟨yv, hyv0⟩
    have hxv : ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv) := by
      simpa [choraEvalTerm_proof_irrel M d x _ hx] using hxv0
    have hyv : ChoraEvalTerm M y hy pt env = baseObj M (M.natEmbed yv) := by
      simpa [choraEvalTerm_proof_irrel M d y _ hy] using hyv0
    have hforall := (forallF_eval_canon2 M trPred _ hF hImp pt env cEnv).1 hfor
    have hImpG := hforall (preCnfLtGoodS M)
    rw [impF_eval M trPred] at hImpG
    have hBodyEval : ChoraEvalWith M trPred (preCnfLtBodyF (var 0)) hBodyScope
        pt (choraPushEnv (preCnfLtGoodS M) env) cEnv := by
      exact (preCnfLtBodyF_eval M trPred (var 0) hSscope hBodyScope pt
        (choraPushEnv (preCnfLtGoodS M) env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero] using preCnfLtGoodS_closed M)
    have hTarget := hImpG hBodyEval
    rcases (preCnfLtInner_eval M trPred x y hx hy (preCnfLtGoodS M) env cEnv
      hInnerScope pt xv yv hxv hyv).1 hTarget with ⟨p, hpair, hmem⟩
    rw [mem_preCnfLtGoodS] at hmem
    rcases hmem with ⟨xv', yv', hp', hlt'⟩
    have hpair' := Nat.pair_eq_pair.mp (hpair.trans hp')
    exact ⟨xv, yv, hxv, hyv, by simpa [hpair'.1, hpair'.2] using hlt'⟩
  · rintro ⟨xv, yv, hxv, hyv, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [stdNatF_eval_auto M trPred x hstdxScope pt env cEnv]
      exact ⟨xv, by simpa [choraEvalTerm_proof_irrel M d x _ hx] using hxv⟩
    · rw [stdNatF_eval_auto M trPred y hstdyScope pt env cEnv]
      exact ⟨yv, by simpa [choraEvalTerm_proof_irrel M d y _ hy] using hyv⟩
    · rw [forallF_eval_canon2 M trPred _ hF hImp]
      intro S
      rw [impF_eval M trPred]
      intro hBodyEval
      have hClosure := (preCnfLtBodyF_eval M trPred (var 0) hSscope hBodyScope pt
        (choraPushEnv S env) cEnv).1 hBodyEval
      have hClosureS : PreCnfLtClosed M S := by
        simpa [choraEvalTerm_var_zero] using hClosure
      have hmem := preCnfLt_closed_mem M S hClosureS xv yv hlt
      exact (preCnfLtInner_eval M trPred x y hx hy S env cEnv hInnerScope pt xv yv
        hxv hyv).2 ⟨Nat.pair xv yv, rfl, hmem⟩

theorem preCnfLtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (x y : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (preCnfLtF x y) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv yv : ℕ)
    (hxv : ChoraEvalTerm M x hx pt env = baseObj M (M.natEmbed xv))
    (hyv : ChoraEvalTerm M y hy pt env = baseObj M (M.natEmbed yv)) :
    ChoraEvalWith M trPred (preCnfLtF x y) h pt env cEnv ↔
      (PreCNF.decode xv).lt (PreCNF.decode yv) = true := by
  rw [preCnfLtF_eval M trPred x y hx hy h pt env cEnv]
  constructor
  · rintro ⟨xv', yv', hxv', hyv', hlt⟩
    have e1 : xv' = xv := M.natEmbed_inj (baseObj_injective M (hxv'.symm.trans hxv))
    have e2 : yv' = yv := M.natEmbed_inj (baseObj_injective M (hyv'.symm.trans hyv))
    simpa [e1, e2] using hlt
  · intro hlt
    exact ⟨xv, yv, hxv, hyv, hlt⟩
