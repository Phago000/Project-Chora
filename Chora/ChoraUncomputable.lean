/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraGrowth
public import Chora.PartrecDef

/-!
# Eventual domination and uncomputability

Every total computable function is eventually strictly dominated by each
level of the Chora hierarchy, by the diagonal hierarchy, and by the seven-fold
Chora engine.  In particular the latter three functions are not computable.
-/

set_option linter.style.longLine false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

/-- The level-zero search formula using a `noTr` graph definition `form`. -/
private def evalGraphAt (form : ChoraTerm → ChoraTerm → ChoraFormula) (n : ℕ) :
    ChoraFormula :=
  existsF (andF (binNatF n (var 0)) (form (var 0) .x))

private theorem evalGraphAt_wellScoped
    {form : ChoraTerm → ChoraTerm → ChoraFormula}
    (hws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (form x y) = true) (n : ℕ) :
    WellScopedChora 0 0 (evalGraphAt form n) = true := by
  unfold evalGraphAt
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact binNatF_wellScoped (wellScoped_var (d := 1) (by omega))
  · exact hws (wellScoped_var (d := 1) (by omega)) rfl

private theorem evalGraphAt_noTr
    {form : ChoraTerm → ChoraTerm → ChoraFormula}
    (hno : ∀ x y, noTr (form x y) = true) (n : ℕ) :
    noTr (evalGraphAt form n) = true := by
  unfold evalGraphAt
  simp [noTr, existsF, andF, binNatF_noTr, hno]

/-- Every total computable function is eventually named by a `noTr` closed
Chora formula of length at most the input. -/
private theorem choraComputable_eventually_named (M : UniverseModel.{u})
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N₀ : ℕ, 10 ^ 10 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ φ : ChoraFormula, noTr φ = true ∧ φ.len ≤ n ∧
          ChoraName M 0 φ (f n) := by
  let fp : ℕ →. ℕ := fun n => Part.some (f n)
  have hfp : Nat.Partrec fp := by
    have h := Partrec.nat_iff.mp hf.partrec
    exact h
  rcases partrec_choraGraphDefinable M hfp with ⟨form, hws, hno, hEval⟩
  let C : ℕ := (form (var 0) ChoraTerm.x).len
  let N₀ : ℕ := max (10 ^ 10) (2 * C + 100)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn10 : 10 ^ 10 ≤ n := le_trans (le_max_left _ _) hn
  have hC : 2 * C + 100 ≤ n := le_trans (le_max_right _ _) hn
  let φ : ChoraFormula := evalGraphAt form n
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact evalGraphAt_noTr hno n
  · have hbin := binNatF_len_le_div_eight (n := n) hn10
      (t := var 0) (by rw [var_len 0]; norm_num)
    unfold φ evalGraphAt
    simp only [existsF_len, andF_len]
    dsimp [C] at hC ⊢
    omega
  · have hwsW : WellScopedChora 0 0 φ = true :=
      evalGraphAt_wellScoped hws n
    have hwsUnary : UnaryClosed φ = true := hwsW
    refine ⟨hwsUnary, fun a => ?_⟩
    change ChoraEval M 0 φ hwsW a Fin.elim0 Fin.elim0 ↔
      a = baseObj M (M.natEmbed (f n))
    have hExp := hwsW
    unfold φ evalGraphAt at hExp
    have hBody := wf_existsF_body hExp
    have hBin := wf_andF_left hBody
    have hForm := wf_andF_right hBody
    have hv0 : WellScopedChoraTerm 1 (var 0) = true :=
      wellScoped_var (d := 1) (by omega)
    have hxw : WellScopedChoraTerm 1 ChoraTerm.x = true := rfl
    rw [choraEval_zero_iff_evalWith]
    rw [choraEvalWith_proof_irrel M (fun _ _ => False) (evalGraphAt form n)
      hwsW hExp a Fin.elim0 Fin.elim0]
    unfold evalGraphAt
    rw [existsF_eval_canon M (fun _ _ => False) _ hExp hBody a
      Fin.elim0 Fin.elim0]
    constructor
    · rintro ⟨y, hy⟩
      rw [andF_eval_canonical M (fun _ _ => False) _ _ (h := hBody)
        hBin hForm a (choraPushEnv y Fin.elim0) Fin.elim0] at hy
      rcases hy with ⟨hBinE, hFormE⟩
      have hBinVal := (binNatF_eval M (fun _ _ => False) (d := 1) (cd := 0)
        n (var 0) hv0 hBin a (choraPushEnv y Fin.elim0) Fin.elim0).1 hBinE
      have hyVal : y = baseObj M (M.natEmbed n) := by
        simpa only [choraEvalTerm_var_zero] using hBinVal
      rcases (hEval (fun _ _ => False) (d := 1) (var 0) .x hv0 hxw hForm
        a (choraPushEnv y Fin.elim0) Fin.elim0).1 hFormE with
        ⟨xv, yv, hxvE, hyvE, hymem⟩
      have hxvEq : xv = n := by
        have hyv : y = baseObj M (M.natEmbed xv) := by
          simpa only [choraEvalTerm_var_zero] using hxvE
        exact M.natEmbed_inj (baseObj_injective M (hyv.symm.trans hyVal))
      have hyvMem : yv ∈ Part.some (f xv) := by
        simpa only [fp] using hymem
      have hyvFn : yv = f xv := by
        simpa using hyvMem
      have hyvEq : yv = f n := by
        simpa only [hxvEq] using hyvFn
      have hyvOut : a = baseObj M (M.natEmbed yv) := by
        simpa only [ChoraEvalTerm] using hyvE
      rw [hyvOut, hyvEq]
    · intro ha
      refine ⟨baseObj M (M.natEmbed n), ?_⟩
      apply (andF_eval_canonical M (fun _ _ => False) _ _ (h := hBody)
        hBin hForm a
        (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0)
        Fin.elim0).2
      constructor
      · exact (binNatF_eval M (fun _ _ => False) (d := 1) (cd := 0)
          n (var 0) hv0 hBin a
          (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0)
          Fin.elim0).2 (by simp only [choraEvalTerm_var_zero])
      · apply (hEval (fun _ _ => False) (d := 1) (var 0) .x hv0 hxw hForm
          a (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0)
          Fin.elim0).2
        refine ⟨n, f n, ?_, ?_, ?_⟩
        · simp only [choraEvalTerm_var_zero]
        · simpa only [ChoraEvalTerm] using ha
        · change f n ∈ Part.some (f n)
          exact Part.mem_some (f n)

/-- Each fixed level of the hierarchy eventually strictly dominates every
total computable function. -/
theorem choraHier_dominates_computable (M : UniverseModel.{u}) (level : ℕ)
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, f n < ChoraHier M level n := by
  rcases choraComputable_eventually_named M hf with ⟨N₀, _, hN⟩
  refine ⟨N₀, fun n hn => ?_⟩
  rcases hN n hn with ⟨φ, hno, hlen, hname⟩
  exact lt_choraHier_of_noTr_name M (level := level) φ hno hlen hname

/-- The diagonal hierarchy eventually strictly dominates every total
computable function. -/
theorem choraDiag_dominates_computable (M : UniverseModel.{u})
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, f n < ChoraDiag M n := by
  rcases choraComputable_eventually_named M hf with ⟨N₀, _, hN⟩
  refine ⟨N₀, fun n hn => ?_⟩
  rcases hN n hn with ⟨φ, hno, hlen, hname⟩
  exact lt_choraDiag_of_noTr_name M φ hno hlen hname

/-- The seven-fold Chora engine eventually strictly dominates every total
computable function. -/
theorem choraEngine_dominates_computable (M : UniverseModel.{u})
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, f n < ChoraEngine M n := by
  rcases choraComputable_eventually_named M hf with ⟨N₀, hN₀, hN⟩
  refine ⟨N₀, fun n hn => ?_⟩
  rcases hN n hn with ⟨φ, hno, hlen, hname⟩
  have hdiag := lt_choraDiag_of_noTr_name M φ hno hlen hname
  have hengine := choraDiag_lt_choraEngine M (le_trans hN₀ hn)
  exact lt_trans hdiag hengine

/-- No fixed level of the Chora hierarchy is computable. -/
theorem choraHier_not_computable (M : UniverseModel.{u}) (level : ℕ) :
    ¬ Computable (ChoraHier M level) := by
  intro hc
  rcases choraHier_dominates_computable M level hc with ⟨N₀, hN⟩
  exact (lt_irrefl (ChoraHier M level N₀)) (hN N₀ le_rfl)

/-- The diagonal hierarchy is not computable. -/
theorem choraDiag_not_computable (M : UniverseModel.{u}) :
    ¬ Computable (ChoraDiag M) := by
  intro hc
  rcases choraDiag_dominates_computable M hc with ⟨N₀, hN⟩
  exact (lt_irrefl (ChoraDiag M N₀)) (hN N₀ le_rfl)

/-- The seven-fold Chora engine is not computable. -/
theorem choraEngine_not_computable (M : UniverseModel.{u}) :
    ¬ Computable (ChoraEngine M) := by
  intro hc
  rcases choraEngine_dominates_computable M hc with ⟨N₀, hN⟩
  exact (lt_irrefl (ChoraEngine M N₀)) (hN N₀ le_rfl)
