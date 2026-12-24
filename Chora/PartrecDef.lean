/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.NatPairDef
public import Chora.ChoraAstCode
public import Chora.LNGNAstCode
public import Mathlib.Computability.Partrec

/-!
# No-truth graph definability of all partial recursive functions

This module gives a direct structural proof that every function accepted by
Mathlib's `Nat.Partrec` has a `noTr` Chora graph definition over an arbitrary
`UniverseModel`.  The interpretations of `pair`, `comp`, `prec`, and `rfind`
are matched exactly to their Mathlib graph semantics.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- A partial function has a uniformly well-scoped, `noTr` Chora graph. -/
def ChoraGraphDefinable (M : UniverseModel.{u}) (f : ℕ →. ℕ) : Prop :=
  ∃ form : ChoraTerm → ChoraTerm → ChoraFormula,
    (∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (form x y) = true) ∧
    (∀ (x y : ChoraTerm), noTr (form x y) = true) ∧
    (∀ (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
      {d : ℕ} (x y : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
      (hy : WellScopedChoraTerm d y = true)
      (h : WellScopedChora d 0 (form x y) = true)
      (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
      (cEnv : Fin 0 → MetaClass M.Carrier),
      ChoraEvalWith M trPred (form x y) h a env cEnv ↔
        ∃ xv yv : ℕ,
          ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv) ∧
          ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv) ∧
          yv ∈ f xv)

private def GraphEval (M : UniverseModel.{u}) (f : ℕ →. ℕ)
    (form : ChoraTerm → ChoraTerm → ChoraFormula) : Prop :=
  ∀ (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (x y : ChoraTerm) (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (form x y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier),
    ChoraEvalWith M trPred (form x y) h a env cEnv ↔
      ∃ xv yv : ℕ,
        ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv) ∧
        ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv) ∧
        yv ∈ f xv

private theorem part_mem_pair_apply {f g : Part ℕ} {y : ℕ} :
    y ∈ (Nat.pair <$> f <*> g) ↔
      ∃ a ∈ f, ∃ b ∈ g, Nat.pair a b = y := by
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨p, hp, b, hb, hp'⟩
    rcases hp with ⟨a, ha, rfl⟩
    exact ⟨a, ha, b, hb, hp'⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Nat.pair a, ?_, b, hb, rfl⟩
    exact ⟨a, ha, rfl⟩

/-! ## The two constant graphs -/

private def zeroForm (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (zeroF y)

private theorem zeroForm_wellScoped {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (zeroForm x y) = true :=
  andF_wellScoped (stdNatF_wellScoped hx) (zeroF_wellScoped hy)

private theorem zeroForm_noTr (x y : ChoraTerm) : noTr (zeroForm x y) = true :=
  andF_noTr (stdNatF_noTr x) (zeroF_noTr y)

private theorem choraGraphDefinable_zero (M : UniverseModel.{u}) :
    ChoraGraphDefinable M (pure 0) := by
  refine ⟨fun x y => zeroForm x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact zeroForm_wellScoped hx hy
  · intro x y
    exact zeroForm_noTr x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (zeroForm x y) = true :=
      zeroForm_wellScoped hx hy
    rw [choraEvalWith_proof_irrel M trPred (zeroForm x y) h hws a env cEnv]
    unfold zeroForm at hws ⊢
    rw [andF_eval_canonical M trPred (stdNatF x) (zeroF y) (h := hws)
      (stdNatF_wellScoped hx) (zeroF_wellScoped hy) a env cEnv]
    constructor
    · rintro ⟨hStdX, hZeroY⟩
      rcases (stdNatF_eval M trPred x (stdNatF_wellScoped hx) hx
        a env cEnv).1 hStdX with ⟨xv, hxval⟩
      have hyval := (zeroF_eval M trPred y (zeroF_wellScoped hy) hy
        a env cEnv).1 hZeroY
      refine ⟨xv, 0, hxval, hyval, ?_⟩
      change 0 ∈ (Part.some 0 : Part ℕ)
      exact Part.mem_some 0
    · rintro ⟨xv, yv, hxval, hyval, hymem⟩
      have hyv : yv = 0 := by
        have hmem : yv ∈ (Part.some 0 : Part ℕ) := hymem
        simpa using hmem
      subst hyv
      constructor
      · exact (stdNatF_eval M trPred x (stdNatF_wellScoped hx) hx
          a env cEnv).2 ⟨xv, hxval⟩
      · exact (zeroF_eval M trPred y (zeroF_wellScoped hy) hy
          a env cEnv).2 hyval

private def succForm (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (succF x y)

private theorem succForm_wellScoped {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (succForm x y) = true :=
  andF_wellScoped (stdNatF_wellScoped hx) (succF_wellScoped hx hy)

private theorem succForm_noTr (x y : ChoraTerm) : noTr (succForm x y) = true :=
  andF_noTr (stdNatF_noTr x) (succF_noTr x y)

private theorem choraGraphDefinable_succ (M : UniverseModel.{u}) :
    ChoraGraphDefinable M (↑Nat.succ) := by
  refine ⟨fun x y => succForm x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact succForm_wellScoped hx hy
  · intro x y
    exact succForm_noTr x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (succForm x y) = true :=
      succForm_wellScoped hx hy
    rw [choraEvalWith_proof_irrel M trPred (succForm x y) h hws a env cEnv]
    unfold succForm at hws ⊢
    rw [andF_eval_canonical M trPred (stdNatF x) (succF x y) (h := hws)
      (stdNatF_wellScoped hx) (succF_wellScoped hx hy) a env cEnv]
    constructor
    · rintro ⟨hStdX, hSuccXY⟩
      rcases (stdNatF_eval M trPred x (stdNatF_wellScoped hx) hx
        a env cEnv).1 hStdX with ⟨xv, hxval⟩
      have hyval := (succF_eval_nat_rewrite M trPred x y
        (hu := hx) (hv := hy) (h := succF_wellScoped hx hy)
        (a := a) (env := env) (cEnv := cEnv) xv hxval).1 hSuccXY
      refine ⟨xv, xv + 1, hxval, hyval, ?_⟩
      simp
    · rintro ⟨xv, yv, hxval, hyval, hymem⟩
      have hyv : yv = Nat.succ xv := by simpa using hymem
      subst hyv
      constructor
      · exact (stdNatF_eval M trPred x (stdNatF_wellScoped hx) hx
          a env cEnv).2 ⟨xv, hxval⟩
      · exact (succF_eval_nat_rewrite M trPred x y
          (hu := hx) (hv := hy) (h := succF_wellScoped hx hy)
          (a := a) (env := env) (cEnv := cEnv) xv hxval).2 hyval

/-! ## Unpairing -/

private def leftForm (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (andF (stdNatF y)
    (existsF (natPairF (liftTerm 1 y) (var 0) (liftTerm 1 x))))

private theorem leftForm_wellScoped {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (leftForm x y) = true := by
  unfold leftForm
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply andF_wellScoped
  · exact stdNatF_wellScoped hy
  apply existsF_wellScoped
  exact natPairF_wellScoped
    (wellScoped_liftTerm 1 hy)
    (wellScoped_var (d := d + 1) (by omega))
    (wellScoped_liftTerm 1 hx)

private theorem leftForm_noTr (x y : ChoraTerm) : noTr (leftForm x y) = true := by
  unfold leftForm
  simp [noTr, andF, existsF, stdNatF_noTr, natPairF_noTr]

private theorem choraGraphDefinable_left (M : UniverseModel.{u}) :
    ChoraGraphDefinable M (↑fun n : ℕ => (Nat.unpair n).1) := by
  refine ⟨fun x y => leftForm x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact leftForm_wellScoped hx hy
  · intro x y
    exact leftForm_noTr x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (leftForm x y) = true :=
      leftForm_wellScoped hx hy
    rw [choraEvalWith_proof_irrel M trPred (leftForm x y) h hws a env cEnv]
    unfold leftForm at hws ⊢
    have hStdX := wf_andF_left hws
    have hRest := wf_andF_right hws
    have hStdY := wf_andF_left hRest
    have hExists := wf_andF_right hRest
    have hBody := wf_existsF_body hExists
    rw [andF_eval_canonical M trPred (stdNatF x) _ (h := hws) hStdX hRest
      a env cEnv]
    rw [andF_eval_canonical M trPred (stdNatF y) _ (h := hRest) hStdY hExists
      a env cEnv]
    rw [existsF_eval_canon M trPred _ hExists hBody a env cEnv]
    have hbodyEval (yW : HigherObj M.Carrier) :
        ChoraEvalWith M trPred
          (natPairF (liftTerm 1 y) (var 0) (liftTerm 1 x)) hBody
          a (choraPushEnv yW env) cEnv ↔
          ∃ mv nv qv : ℕ,
            ChoraEvalTerm M (liftTerm 1 y) (wellScoped_liftTerm 1 hy)
                a (choraPushEnv yW env) = baseObj M (M.natEmbed mv) ∧
            ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega))
                a (choraPushEnv yW env) = baseObj M (M.natEmbed nv) ∧
            ChoraEvalTerm M (liftTerm 1 x) (wellScoped_liftTerm 1 hx)
                a (choraPushEnv yW env) = baseObj M (M.natEmbed qv) ∧
            Nat.pair mv nv = qv :=
      natPairF_eval M trPred (liftTerm 1 y) (var 0) (liftTerm 1 x)
        (wellScoped_liftTerm 1 hy)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hx) hBody a (choraPushEnv yW env) cEnv
    constructor
    · rintro ⟨hStdXE, hStdYE, z, hz⟩
      rcases (stdNatF_eval M trPred x hStdX hx a env cEnv).1 hStdXE with
        ⟨xv, hxval⟩
      rcases (stdNatF_eval M trPred y hStdY hy a env cEnv).1 hStdYE with
        ⟨yv, hyval⟩
      rw [hbodyEval z] at hz
      rcases hz with ⟨mv, nv, qv, hmv, _hnv, hqv, hpair⟩
      have hmvEq : mv = yv := by
        have hval : ChoraEvalTerm M (liftTerm 1 y)
            (wellScoped_liftTerm 1 hy) a (choraPushEnv z env) =
              baseObj M (M.natEmbed yv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d y _ hy, hyval]
        exact M.natEmbed_inj (baseObj_injective M (hmv.symm.trans hval))
      have hqvEq : qv = xv := by
        have hval : ChoraEvalTerm M (liftTerm 1 x)
            (wellScoped_liftTerm 1 hx) a (choraPushEnv z env) =
              baseObj M (M.natEmbed xv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d x _ hx, hxval]
        exact M.natEmbed_inj (baseObj_injective M (hqv.symm.trans hval))
      refine ⟨xv, yv, hxval, hyval, ?_⟩
      rw [← hmvEq, ← hqvEq, ← hpair]
      simp [Nat.unpair_pair]
    · rintro ⟨xv, yv, hxval, hyval, hyv⟩
      have hstdX : ChoraEvalWith M trPred (stdNatF x) hStdX a env cEnv :=
        (stdNatF_eval M trPred x hStdX hx a env cEnv).2 ⟨xv, hxval⟩
      have hstdY : ChoraEvalWith M trPred (stdNatF y) hStdY a env cEnv :=
        (stdNatF_eval M trPred y hStdY hy a env cEnv).2 ⟨yv, hyval⟩
      refine ⟨hstdX, hstdY, baseObj M (M.natEmbed (Nat.unpair xv).2), ?_⟩
      rw [hbodyEval]
      have hyvEq : yv = (Nat.unpair xv).1 := by simpa using hyv
      refine ⟨yv, (Nat.unpair xv).2, xv, ?_, ?_, ?_, ?_⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      · simp only [choraEvalTerm_var_zero]
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      · rw [hyvEq, Nat.pair_unpair]

private def rightForm (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (andF (stdNatF y)
    (existsF (natPairF (var 0) (liftTerm 1 y) (liftTerm 1 x))))

private theorem rightForm_wellScoped {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (rightForm x y) = true := by
  unfold rightForm
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply andF_wellScoped
  · exact stdNatF_wellScoped hy
  apply existsF_wellScoped
  exact natPairF_wellScoped
    (wellScoped_var (d := d + 1) (by omega))
    (wellScoped_liftTerm 1 hy)
    (wellScoped_liftTerm 1 hx)

private theorem rightForm_noTr (x y : ChoraTerm) : noTr (rightForm x y) = true := by
  unfold rightForm
  simp [noTr, andF, existsF, stdNatF_noTr, natPairF_noTr]

private theorem choraGraphDefinable_right (M : UniverseModel.{u}) :
    ChoraGraphDefinable M (↑fun n : ℕ => (Nat.unpair n).2) := by
  refine ⟨fun x y => rightForm x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact rightForm_wellScoped hx hy
  · intro x y
    exact rightForm_noTr x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (rightForm x y) = true :=
      rightForm_wellScoped hx hy
    rw [choraEvalWith_proof_irrel M trPred (rightForm x y) h hws a env cEnv]
    unfold rightForm at hws ⊢
    have hStdX := wf_andF_left hws
    have hRest := wf_andF_right hws
    have hStdY := wf_andF_left hRest
    have hExists := wf_andF_right hRest
    have hBody := wf_existsF_body hExists
    rw [andF_eval_canonical M trPred (stdNatF x) _ (h := hws) hStdX hRest
      a env cEnv]
    rw [andF_eval_canonical M trPred (stdNatF y) _ (h := hRest) hStdY hExists
      a env cEnv]
    rw [existsF_eval_canon M trPred _ hExists hBody a env cEnv]
    have hbodyEval (yW : HigherObj M.Carrier) :
        ChoraEvalWith M trPred
          (natPairF (var 0) (liftTerm 1 y) (liftTerm 1 x)) hBody
          a (choraPushEnv yW env) cEnv ↔
          ∃ mv nv qv : ℕ,
            ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega))
                a (choraPushEnv yW env) = baseObj M (M.natEmbed mv) ∧
            ChoraEvalTerm M (liftTerm 1 y) (wellScoped_liftTerm 1 hy)
                a (choraPushEnv yW env) = baseObj M (M.natEmbed nv) ∧
            ChoraEvalTerm M (liftTerm 1 x) (wellScoped_liftTerm 1 hx)
                a (choraPushEnv yW env) = baseObj M (M.natEmbed qv) ∧
            Nat.pair mv nv = qv :=
      natPairF_eval M trPred (var 0) (liftTerm 1 y) (liftTerm 1 x)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hy)
        (wellScoped_liftTerm 1 hx) hBody a (choraPushEnv yW env) cEnv
    constructor
    · rintro ⟨hStdXE, hStdYE, z, hz⟩
      rcases (stdNatF_eval M trPred x hStdX hx a env cEnv).1 hStdXE with
        ⟨xv, hxval⟩
      rcases (stdNatF_eval M trPred y hStdY hy a env cEnv).1 hStdYE with
        ⟨yv, hyval⟩
      rw [hbodyEval z] at hz
      rcases hz with ⟨mv, nv, qv, _hmv, hnv, hqv, hpair⟩
      have hnvEq : nv = yv := by
        have hval : ChoraEvalTerm M (liftTerm 1 y)
            (wellScoped_liftTerm 1 hy) a (choraPushEnv z env) =
              baseObj M (M.natEmbed yv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d y _ hy, hyval]
        exact M.natEmbed_inj (baseObj_injective M (hnv.symm.trans hval))
      have hqvEq : qv = xv := by
        have hval : ChoraEvalTerm M (liftTerm 1 x)
            (wellScoped_liftTerm 1 hx) a (choraPushEnv z env) =
              baseObj M (M.natEmbed xv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d x _ hx, hxval]
        exact M.natEmbed_inj (baseObj_injective M (hqv.symm.trans hval))
      refine ⟨xv, yv, hxval, hyval, ?_⟩
      rw [← hnvEq, ← hqvEq, ← hpair]
      simp [Nat.unpair_pair]
    · rintro ⟨xv, yv, hxval, hyval, hyv⟩
      have hstdX : ChoraEvalWith M trPred (stdNatF x) hStdX a env cEnv :=
        (stdNatF_eval M trPred x hStdX hx a env cEnv).2 ⟨xv, hxval⟩
      have hstdY : ChoraEvalWith M trPred (stdNatF y) hStdY a env cEnv :=
        (stdNatF_eval M trPred y hStdY hy a env cEnv).2 ⟨yv, hyval⟩
      refine ⟨hstdX, hstdY, baseObj M (M.natEmbed (Nat.unpair xv).1), ?_⟩
      rw [hbodyEval]
      have hyvEq : yv = (Nat.unpair xv).2 := by simpa using hyv
      refine ⟨(Nat.unpair xv).1, yv, xv, ?_, ?_, ?_, ?_⟩
      · simp only [choraEvalTerm_var_zero]
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      · rw [hyvEq, Nat.pair_unpair]

/-! ## Paired outputs -/

private def pairGraphForm (ff gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (ff (liftTerm 2 x) (var 1))
      (andF (gg (liftTerm 2 x) (var 0))
        (natPairF (var 1) (var 0) (liftTerm 2 y)))))

private theorem pairGraphForm_wellScoped
    {ff gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (ff x y) = true)
    (hgws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (gg x y) = true)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (pairGraphForm ff gg x y) = true := by
  have hx2 := wellScoped_liftTerm 2 hx
  have hy2 := wellScoped_liftTerm 2 hy
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  unfold pairGraphForm
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact hfws hx2 hv1
  apply andF_wellScoped
  · exact hgws hx2 hv0
  · exact natPairF_wellScoped hv1 hv0 hy2

private theorem pairGraphForm_noTr (ff gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (hfno : ∀ x y, noTr (ff x y) = true)
    (hgno : ∀ x y, noTr (gg x y) = true) (x y : ChoraTerm) :
    noTr (pairGraphForm ff gg x y) = true := by
  unfold pairGraphForm
  simp [noTr, existsF, andF, hfno, hgno, natPairF_noTr]

private theorem choraGraphDefinable_pair (M : UniverseModel.{u}) {f g : ℕ →. ℕ}
    (hf : ChoraGraphDefinable M f) (hg : ChoraGraphDefinable M g) :
    ChoraGraphDefinable M (fun n => Nat.pair <$> f n <*> g n) := by
  rcases hf with ⟨ff, hfws, hfno, hfe⟩
  rcases hg with ⟨gg, hgws, hgno, hge⟩
  refine ⟨fun x y => pairGraphForm ff gg x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact pairGraphForm_wellScoped hfws hgws hx hy
  · intro x y
    exact pairGraphForm_noTr ff gg hfno hgno x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (pairGraphForm ff gg x y) = true :=
      pairGraphForm_wellScoped hfws hgws hx hy
    rw [choraEvalWith_proof_irrel M trPred (pairGraphForm ff gg x y) h hws
      a env cEnv]
    unfold pairGraphForm at hws ⊢
    have hExists1 := hws
    have hExists2 := wf_existsF_body hws
    have hBody := wf_existsF_body hExists2
    have hF := wf_andF_left hBody
    have hRest := wf_andF_right hBody
    have hG := wf_andF_left hRest
    have hPair := wf_andF_right hRest
    have hx2 := wellScoped_liftTerm 2 hx
    have hy2 := wellScoped_liftTerm 2 hy
    have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
      wellScoped_var (d := d + 2) (by omega)
    have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
      wellScoped_var (d := d + 2) (by omega)
    rw [existsF_eval_canon M trPred _ hExists1 hExists2 a env cEnv]
    constructor
    · rintro ⟨z1, hz1⟩
      rw [existsF_eval_canon M trPred _ hExists2 hBody a (choraPushEnv z1 env)
        cEnv] at hz1
      rcases hz1 with ⟨z2, hz2⟩
      let env2 : Fin (d + 2) → HigherObj M.Carrier :=
        choraPushEnv z2 (choraPushEnv z1 env)
      have hBodyE := (andF_eval_canonical M trPred _ _ (h := hBody) hF hRest
        a env2 cEnv).1 hz2
      rcases hBodyE with ⟨hFE, hRestE⟩
      have hRestE' := (andF_eval_canonical M trPred _ _ (h := hRest) hG hPair
        a env2 cEnv).1 hRestE
      rcases hRestE' with ⟨hGE, hPairE⟩
      rcases (hfe trPred (d := d + 2) (liftTerm 2 x) (var 1) hx2 hv1 hF
        a env2 cEnv).1 hFE with ⟨xv, a1, hxE1, hv1E, ha1f⟩
      rcases (hge trPred (d := d + 2) (liftTerm 2 x) (var 0) hx2 hv0 hG
        a env2 cEnv).1 hGE with ⟨xv', b1, hxE2, hv0E, hb1g⟩
      rcases (natPairF_eval M trPred (var 1) (var 0) (liftTerm 2 y)
        hv1 hv0 hy2 hPair a env2 cEnv).1 hPairE with
        ⟨a2, b2, yvL, hv1E2, hv0E2, hyE, hpair⟩
      have hxvEq : xv = xv' :=
        M.natEmbed_inj (baseObj_injective M (hxE1.symm.trans hxE2))
      subst hxvEq
      have haEq : a1 = a2 := by
        have h1 : z1 = baseObj M (M.natEmbed a1) := by
          simpa only [env2, choraEvalTerm_var_succ_auto,
            choraEvalTerm_var_zero] using hv1E
        have h2 : z1 = baseObj M (M.natEmbed a2) := by
          simpa only [env2, choraEvalTerm_var_succ_auto,
            choraEvalTerm_var_zero] using hv1E2
        exact M.natEmbed_inj (baseObj_injective M (h1.symm.trans h2))
      have hbEq : b1 = b2 := by
        have h1 : z2 = baseObj M (M.natEmbed b1) := by
          simpa only [env2, choraEvalTerm_var_zero] using hv0E
        have h2 : z2 = baseObj M (M.natEmbed b2) := by
          simpa only [env2, choraEvalTerm_var_zero] using hv0E2
        exact M.natEmbed_inj (baseObj_injective M (h1.symm.trans h2))
      have hxval : ChoraEvalTerm M x hx a env =
          baseObj M (M.natEmbed xv) := by
        simpa only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx] using hxE1
      have hyval : ChoraEvalTerm M y hy a env =
          baseObj M (M.natEmbed yvL) := by
        simpa only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy] using hyE
      refine ⟨xv, yvL, hxval, hyval, ?_⟩
      apply part_mem_pair_apply.mpr
      refine ⟨a1, ?_, b1, ?_, ?_⟩
      · exact ha1f
      · exact hb1g
      · rw [haEq, hbEq]
        exact hpair
    · rintro ⟨xv, yv, hxval, hyval, hymem⟩
      rw [part_mem_pair_apply] at hymem
      rcases hymem with ⟨a0, ha0, b0, hb0, hpair⟩
      refine ⟨baseObj M (M.natEmbed a0), ?_⟩
      rw [existsF_eval_canon M trPred _ hExists2 hBody a
        (choraPushEnv (baseObj M (M.natEmbed a0)) env) cEnv]
      refine ⟨baseObj M (M.natEmbed b0), ?_⟩
      let env2 : Fin (d + 2) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M (M.natEmbed b0))
          (choraPushEnv (baseObj M (M.natEmbed a0)) env)
      have hxLift : ChoraEvalTerm M (liftTerm 2 x) hx2 a env2 =
          baseObj M (M.natEmbed xv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      have hyLift : ChoraEvalTerm M (liftTerm 2 y) hy2 a env2 =
          baseObj M (M.natEmbed yv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      have hval1 : ChoraEvalTerm M (var 1) hv1 a env2 =
          baseObj M (M.natEmbed a0) := by
        simp only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      have hval0 : ChoraEvalTerm M (var 0) hv0 a env2 =
          baseObj M (M.natEmbed b0) := by
        simp only [env2, choraEvalTerm_var_zero]
      have hFE : ChoraEvalWith M trPred
          (ff (liftTerm 2 x) (var 1)) hF a env2 cEnv :=
        (hfe trPred (d := d + 2) (liftTerm 2 x) (var 1) hx2 hv1 hF
          a env2 cEnv).2 ⟨xv, a0, hxLift, hval1, ha0⟩
      have hGE : ChoraEvalWith M trPred
          (gg (liftTerm 2 x) (var 0)) hG a env2 cEnv :=
        (hge trPred (d := d + 2) (liftTerm 2 x) (var 0) hx2 hv0 hG
          a env2 cEnv).2 ⟨xv, b0, hxLift, hval0, hb0⟩
      have hPairE : ChoraEvalWith M trPred
          (natPairF (var 1) (var 0) (liftTerm 2 y)) hPair a env2 cEnv :=
        (natPairF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 y)
          hv1 hv0 hy2 hPair a env2 cEnv a0 b0 yv hval1 hval0 hyLift).2 hpair
      exact (andF_eval_canonical M trPred _ _ (h := hBody) hF hRest
        a env2 cEnv).2
        ⟨hFE, (andF_eval_canonical M trPred _ _ (h := hRest) hG hPair
          a env2 cEnv).2 ⟨hGE, hPairE⟩⟩

/-! ## Composition -/

private def compGraphForm (ff gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  existsF (andF (gg (liftTerm 1 x) (var 0))
    (ff (var 0) (liftTerm 1 y)))

private theorem compGraphForm_wellScoped
    {ff gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (ff x y) = true)
    (hgws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (gg x y) = true)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (compGraphForm ff gg x y) = true := by
  have hx1 := wellScoped_liftTerm 1 hx
  have hy1 := wellScoped_liftTerm 1 hy
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  unfold compGraphForm
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact hgws hx1 hv0
  · exact hfws hv0 hy1

private theorem compGraphForm_noTr (ff gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (hfno : ∀ x y, noTr (ff x y) = true)
    (hgno : ∀ x y, noTr (gg x y) = true) (x y : ChoraTerm) :
    noTr (compGraphForm ff gg x y) = true := by
  unfold compGraphForm
  simp [noTr, existsF, andF, hfno, hgno]

private theorem choraGraphDefinable_comp (M : UniverseModel.{u}) {f g : ℕ →. ℕ}
    (hf : ChoraGraphDefinable M f) (hg : ChoraGraphDefinable M g) :
    ChoraGraphDefinable M (fun n => g n >>= f) := by
  rcases hf with ⟨ff, hfws, hfno, hfe⟩
  rcases hg with ⟨gg, hgws, hgno, hge⟩
  refine ⟨fun x y => compGraphForm ff gg x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact compGraphForm_wellScoped hfws hgws hx hy
  · intro x y
    exact compGraphForm_noTr ff gg hfno hgno x y
  · intro trPred d x y hx hy h a env cEnv
    have hws : WellScopedChora d 0 (compGraphForm ff gg x y) = true :=
      compGraphForm_wellScoped hfws hgws hx hy
    rw [choraEvalWith_proof_irrel M trPred (compGraphForm ff gg x y) h hws
      a env cEnv]
    unfold compGraphForm at hws ⊢
    have hExists := hws
    have hBody := wf_existsF_body hws
    have hG := wf_andF_left hBody
    have hF := wf_andF_right hBody
    have hx1 := wellScoped_liftTerm 1 hx
    have hy1 := wellScoped_liftTerm 1 hy
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
      wellScoped_var (d := d + 1) (by omega)
    rw [existsF_eval_canon M trPred _ hExists hBody a env cEnv]
    constructor
    · rintro ⟨z, hz⟩
      rw [andF_eval_canonical M trPred _ _ (h := hBody) hG hF
        a (choraPushEnv z env) cEnv] at hz
      rcases hz with ⟨hGE, hFE⟩
      rcases (hge trPred (d := d + 1) (liftTerm 1 x) (var 0) hx1 hv0 hG
        a (choraPushEnv z env) cEnv).1 hGE with
        ⟨xv, zv, hxE, hvE, hzv⟩
      rcases (hfe trPred (d := d + 1) (var 0) (liftTerm 1 y) hv0 hy1 hF
        a (choraPushEnv z env) cEnv).1 hFE with
        ⟨zv', yv, hvE2, hyE, hyv⟩
      have hzEq : zv = zv' := by
        have h1 : z = baseObj M (M.natEmbed zv) := by
          simpa only [choraEvalTerm_var_zero] using hvE
        have h2 : z = baseObj M (M.natEmbed zv') := by
          simpa only [choraEvalTerm_var_zero] using hvE2
        exact M.natEmbed_inj (baseObj_injective M (h1.symm.trans h2))
      have hxval : ChoraEvalTerm M x hx a env =
          baseObj M (M.natEmbed xv) := by
        simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx] using hxE
      have hyval : ChoraEvalTerm M y hy a env =
          baseObj M (M.natEmbed yv) := by
        simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy] using hyE
      refine ⟨xv, yv, hxval, hyval, ?_⟩
      exact Part.mem_bind_iff.mpr ⟨zv, hzv, by rwa [hzEq]⟩
    · rintro ⟨xv, yv, hxval, hyval, hymem⟩
      rcases Part.mem_bind_iff.mp hymem with ⟨zv, hzv, hyv⟩
      refine ⟨baseObj M (M.natEmbed zv), ?_⟩
      let env1 : Fin (d + 1) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M (M.natEmbed zv)) env
      have hxLift : ChoraEvalTerm M (liftTerm 1 x) hx1 a env1 =
          baseObj M (M.natEmbed xv) := by
        simp only [env1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      have hyLift : ChoraEvalTerm M (liftTerm 1 y) hy1 a env1 =
          baseObj M (M.natEmbed yv) := by
        simp only [env1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      have hvE : ChoraEvalTerm M (var 0) hv0 a env1 =
          baseObj M (M.natEmbed zv) := by
        simp only [env1, choraEvalTerm_var_zero]
      have hGE : ChoraEvalWith M trPred (gg (liftTerm 1 x) (var 0)) hG
          a env1 cEnv :=
        (hge trPred (d := d + 1) (liftTerm 1 x) (var 0) hx1 hv0 hG
          a env1 cEnv).2 ⟨xv, zv, hxLift, hvE, hzv⟩
      have hFE : ChoraEvalWith M trPred (ff (var 0) (liftTerm 1 y)) hF
          a env1 cEnv :=
        (hfe trPred (d := d + 1) (var 0) (liftTerm 1 y) hv0 hy1 hF
          a env1 cEnv).2 ⟨zv, yv, hvE, hyLift, hyv⟩
      apply (andF_eval_canonical M trPred _ _ (h := hBody) hG hF
        a env1 cEnv).2
      exact ⟨hGE, hFE⟩

/-! ## Primitive recursion -/

/-- The recursion equation used by `Nat.Partrec.prec`, with the accumulator
indexed by the current recursion argument. -/
private def precRec (f g : ℕ →. ℕ) (a : ℕ) : ℕ →. ℕ
  | 0 => f a
  | k + 1 =>
      (precRec f g a k) >>= fun v => g (Nat.pair a (Nat.pair k v))

private theorem mem_precRec_succ (f g : ℕ →. ℕ) (a k v : ℕ) :
    v ∈ precRec f g a (k + 1) ↔
      ∃ u ∈ precRec f g a k, v ∈ g (Nat.pair a (Nat.pair k u)) :=
  Part.mem_bind_iff

private theorem prec_unpaired_eq (f g : ℕ →. ℕ) :
    (Nat.unpaired fun a n =>
      Nat.rec (f a)
        (fun y IH => do
          let i ← IH
          g (Nat.pair a (Nat.pair y i)))
        n) =
      fun n => precRec f g (Nat.unpair n).1 (Nat.unpair n).2 := by
  funext n
  rcases h : Nat.unpair n with ⟨a, k⟩
  have hn : n = Nat.pair a k := by
    calc
      n = Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 :=
        (Nat.pair_unpair n).symm
      _ = Nat.pair a k := by rw [h]
  subst n
  clear h
  simp only [Nat.unpaired, Nat.unpair_pair]
  induction k with
  | zero => simp [precRec]
  | succ k ih =>
      simp only [Nat.rec]
      rw [ih]
      rfl

private def precBaseRule (ff : ChoraTerm → ChoraTerm → ChoraFormula)
    (a S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF
    (impF
      (andF (zeroF (var 2))
        (andF (ff (liftTerm 3 a) (var 1))
          (natPairF (var 2) (var 1) (var 0))))
      (.m (var 0) (liftTerm 3 S)))))

private def precStepRule (gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (a S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF
      (andF (stdNatF (var 6))
        (andF (succF (var 6) (var 5))
          (andF (natPairF (var 6) (var 4) (var 2))
            (andF (.m (var 2) (liftTerm 7 S))
              (andF (natPairF (liftTerm 7 a) (var 2) (var 1))
                (andF (gg (var 1) (var 3))
                  (natPairF (var 5) (var 3) (var 0))))))))
      (.m (var 0) (liftTerm 7 S)))))))))

private def precGraphForm (ff gg : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (andF (stdNatF y)
    (existsF (existsF
      (andF (natPairF (var 1) (var 0) (liftTerm 2 x))
        (forallF (impF
          (andF (precBaseRule ff (liftTerm 1 (var 1)) (var 0))
            (precStepRule gg (liftTerm 1 (var 1)) (var 0)))
          (existsF (andF
            (natPairF (liftTerm 1 (var 1)) (liftTerm 4 y) (var 0))
            (.m (var 0) (var 1))))))))))

private theorem precBaseRule_wellScoped
    {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (ff x y) = true)
    {d : ℕ} {a S : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (precBaseRule ff a S) = true := by
  unfold precBaseRule
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (by omega))
    apply andF_wellScoped
    · exact hfws (wellScoped_liftTerm 3 ha)
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
    · exact natPairF_wellScoped
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 hS)

private theorem precStepRule_wellScoped
    {gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hgws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (gg x y) = true)
    {d : ℕ} {a S : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (precStepRule gg a S) = true := by
  have h0 : WellScopedChoraTerm (d + 7) (var 0) = true :=
    wellScoped_var (d := d + 7) (by omega)
  have h1 : WellScopedChoraTerm (d + 7) (var 1) = true :=
    wellScoped_var (d := d + 7) (k := 1) (by omega)
  have h2 : WellScopedChoraTerm (d + 7) (var 2) = true :=
    wellScoped_var (d := d + 7) (k := 2) (by omega)
  have h3 : WellScopedChoraTerm (d + 7) (var 3) = true :=
    wellScoped_var (d := d + 7) (k := 3) (by omega)
  have h4 : WellScopedChoraTerm (d + 7) (var 4) = true :=
    wellScoped_var (d := d + 7) (k := 4) (by omega)
  have h5 : WellScopedChoraTerm (d + 7) (var 5) = true :=
    wellScoped_var (d := d + 7) (k := 5) (by omega)
  have h6 : WellScopedChoraTerm (d + 7) (var 6) = true :=
    wellScoped_var (d := d + 7) (k := 6) (by omega)
  unfold precStepRule
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped h6
    apply andF_wellScoped
    · exact succF_wellScoped h6 h5
    apply andF_wellScoped
    · exact natPairF_wellScoped h6 h4 h2
    apply andF_wellScoped
    · exact memF_wellScoped h2 (wellScoped_liftTerm 7 hS)
    apply andF_wellScoped
    · exact natPairF_wellScoped (wellScoped_liftTerm 7 ha) h2 h1
    apply andF_wellScoped
    · exact hgws h1 h3
    · exact natPairF_wellScoped h5 h3 h0
  · exact memF_wellScoped h0 (wellScoped_liftTerm 7 hS)

private theorem precBaseRule_noTr
    {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfno : ∀ x y, noTr (ff x y) = true) (a S : ChoraTerm) :
    noTr (precBaseRule ff a S) = true := by
  unfold precBaseRule
  simp [noTr, forallF, impF, andF, zeroF_noTr, hfno, natPairF_noTr]

private theorem precStepRule_noTr
    {gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hgno : ∀ x y, noTr (gg x y) = true) (a S : ChoraTerm) :
    noTr (precStepRule gg a S) = true := by
  unfold precStepRule
  simp [noTr, forallF, impF, andF, stdNatF_noTr, succF_noTr,
    hgno, natPairF_noTr]

private theorem precGraphForm_wellScoped
    {ff gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (ff x y) = true)
    (hgws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (gg x y) = true)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (precGraphForm ff gg x y) = true := by
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0' : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv1' : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv1'' : WellScopedChoraTerm (d + 4) (var 1) = true :=
    wellScoped_var (d := d + 4) (k := 1) (by omega)
  have hv0'' : WellScopedChoraTerm (d + 4) (var 0) = true :=
    wellScoped_var (d := d + 4) (by omega)
  unfold precGraphForm
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply andF_wellScoped
  · exact stdNatF_wellScoped hy
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped hv1 hv0 (wellScoped_liftTerm 2 hx)
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact precBaseRule_wellScoped hfws
        (wellScoped_liftTerm 1 hv1) hv0'
    · exact precStepRule_wellScoped hgws
        (wellScoped_liftTerm 1 hv1) hv0'
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact natPairF_wellScoped
        (wellScoped_liftTerm 1 hv1') (wellScoped_liftTerm 4 hy) hv0''
    · exact memF_wellScoped hv0'' hv1''

private theorem precGraphForm_noTr
    {ff gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfno : ∀ x y, noTr (ff x y) = true)
    (hgno : ∀ x y, noTr (gg x y) = true) (x y : ChoraTerm) :
    noTr (precGraphForm ff gg x y) = true := by
  unfold precGraphForm precBaseRule precStepRule
  simp [noTr, andF, existsF, forallF, impF, stdNatF_noTr, natPairF_noTr,
    succF_noTr, zeroF_noTr, hfno, hgno]

private theorem precBaseRule_eval
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {f : ℕ →. ℕ} {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfe : GraphEval M f ff)
    {d : ℕ} {a S : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (precBaseRule ff a S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av : ℕ)
    (haVal : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (precBaseRule ff a S) h x env cEnv ↔
      ∀ vv : ℕ, vv ∈ f av →
        higherMem M (baseObj M (M.natEmbed (Nat.pair 0 vv)))
          (ChoraEvalTerm M S hS x env) := by
  have hExp := h
  unfold precBaseRule at hExp
  have hF1 := wf_forallF_body hExp
  have hF2 := wf_forallF_body hF1
  have hF3 := wf_forallF_body hF2
  have hAnt := wf_impF_left hF3
  have hCon := wf_impF_right hF3
  have hZero := wf_andF_left hAnt
  have hRest := wf_andF_right hAnt
  have hFF := wf_andF_left hRest
  have hPair := wf_andF_right hRest
  have hv0 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv1 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hLiftA : WellScopedChoraTerm (d + 3) (liftTerm 3 a) = true :=
    wellScoped_liftTerm 3 ha
  have hLiftS : WellScopedChoraTerm (d + 3) (liftTerm 3 S) = true :=
    wellScoped_liftTerm 3 hS
  rw [choraEvalWith_proof_irrel M trPred (precBaseRule ff a S) h hExp
    x env cEnv]
  unfold precBaseRule
  rw [forallF_eval_canon M trPred _ hExp hF1 x env cEnv]
  constructor
  · intro hAll vv hvv
    let z0 : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    let z1 : HigherObj M.Carrier := baseObj M (M.natEmbed vv)
    let z2 : HigherObj M.Carrier :=
      baseObj M (M.natEmbed (Nat.pair 0 vv))
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv z0 env
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv z1 env1
    let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z2 env2
    have hInner0 := hAll z0
    rw [forallF_eval_canon M trPred _ hF1 hF2 x env1 cEnv] at hInner0
    have hInner1 := hInner0 z1
    rw [forallF_eval_canon M trPred _ hF2 hF3 x env2 cEnv] at hInner1
    have hInner2 := hInner1 z2
    have hImp := (impF_eval_canon M trPred _ _ hF3 hAnt hCon
      x env3 cEnv).1 hInner2
    have hz0Val : ChoraEvalTerm M (var 2) hv2 x env3 =
        baseObj M (M.natEmbed 0) := by
      simp only [env1, env2, env3, z0, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hz1Val : ChoraEvalTerm M (var 1) hv1 x env3 =
        baseObj M (M.natEmbed vv) := by
      simp only [env1, env2, env3, z1, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hz2Val : ChoraEvalTerm M (var 0) hv0 x env3 =
        baseObj M (M.natEmbed (Nat.pair 0 vv)) := by
      simp only [env1, env2, env3, z2, choraEvalTerm_var_zero]
    have haLiftVal : ChoraEvalTerm M (liftTerm 3 a) hLiftA x env3 =
        baseObj M (M.natEmbed av) := by
      simp only [env1, env2, env3, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha, haVal]
    have hZeroE : ChoraEvalWith M trPred (zeroF (var 2)) hZero
        x env3 cEnv :=
      (zeroF_eval_nat_eq M trPred (var 2) (ht := hv2) (h := hZero)
        (a := x) (env := env3) (cEnv := cEnv) 0 hz0Val).2 rfl
    have hFFE : ChoraEvalWith M trPred
        (ff (liftTerm 3 a) (var 1)) hFF x env3 cEnv :=
      (hfe trPred (d := d + 3) (liftTerm 3 a) (var 1) hLiftA hv1 hFF
        x env3 cEnv).2 ⟨av, vv, haLiftVal, hz1Val, hvv⟩
    have hPairE : ChoraEvalWith M trPred
        (natPairF (var 2) (var 1) (var 0)) hPair x env3 cEnv :=
      (natPairF_eval_nat M trPred (var 2) (var 1) (var 0)
        hv2 hv1 hv0 hPair x env3 cEnv 0 vv (Nat.pair 0 vv)
        hz0Val hz1Val hz2Val).2 rfl
    have hAntE : ChoraEvalWith M trPred
        (andF (zeroF (var 2))
          (andF (ff (liftTerm 3 a) (var 1))
            (natPairF (var 2) (var 1) (var 0)))) hAnt x env3 cEnv := by
      apply (andF_eval_canonical M trPred _ _ (h := hAnt) hZero hRest
        x env3 cEnv).2
      refine ⟨hZeroE, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hRest) hFF hPair
        x env3 cEnv).2
      exact ⟨hFFE, hPairE⟩
    have hConE := hImp hAntE
    have hConMem := hConE
    simp only [ChoraEvalWith] at hConMem
    simpa only [env1, env2, env3, choraEvalTerm_var_zero,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d S _ hS] using hConMem
  · intro hSem z0
    rw [forallF_eval_canon M trPred _ hF1 hF2 x
      (choraPushEnv z0 env) cEnv]
    intro z1
    rw [forallF_eval_canon M trPred _ hF2 hF3 x
      (choraPushEnv z1 (choraPushEnv z0 env)) cEnv]
    intro z2
    apply (impF_eval_canon M trPred _ _ hF3 hAnt hCon
      x (choraPushEnv z2 (choraPushEnv z1 (choraPushEnv z0 env))) cEnv).2
    intro hAntE
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv z0 env
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv z1 env1
    let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z2 env2
    have hAntE' := hAntE
    rw [show choraPushEnv z2 (choraPushEnv z1 (choraPushEnv z0 env)) = env3
      from rfl] at hAntE'
    rcases (andF_eval_canonical M trPred _ _ (h := hAnt) hZero hRest
      x env3 cEnv).1 hAntE' with ⟨hZeroE, hRestE⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hRest) hFF hPair
      x env3 cEnv).1 hRestE with ⟨hFFE, hPairE⟩
    have hz0Eval := (zeroF_eval M trPred (var 2) hZero hv2 x env3 cEnv).1 hZeroE
    have hz0Eq : z0 = baseObj M (M.natEmbed 0) := by
      simpa only [env1, env2, env3, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hz0Eval
    rcases (hfe trPred (d := d + 3) (liftTerm 3 a) (var 1) hLiftA hv1 hFF
      x env3 cEnv).1 hFFE with ⟨av', vv, haE, hz1E, hvv⟩
    have haLiftVal : ChoraEvalTerm M (liftTerm 3 a) hLiftA x env3 =
        baseObj M (M.natEmbed av) := by
      simp only [env1, env2, env3, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha, haVal]
    have havEq : av' = av :=
      M.natEmbed_inj (baseObj_injective M (haE.symm.trans haLiftVal))
    have hz1Eq : z1 = baseObj M (M.natEmbed vv) := by
      simpa only [env1, env2, env3, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hz1E
    rw [havEq] at hvv
    have hSemMem : higherMem M (baseObj M (M.natEmbed (Nat.pair 0 vv)))
        (ChoraEvalTerm M S hS x env) := hSem vv hvv
    rcases (natPairF_eval M trPred (var 2) (var 1) (var 0)
      hv2 hv1 hv0 hPair x env3 cEnv).1 hPairE with
      ⟨p0, p1, p2, hp0, hp1, hp2, hpair⟩
    have hp0Eq : p0 = 0 := by
      have hz0Val : ChoraEvalTerm M (var 2) hv2 x env3 =
          baseObj M (M.natEmbed 0) := by
        simpa only [env1, env2, env3, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero] using hz0Eq
      exact M.natEmbed_inj (baseObj_injective M (hp0.symm.trans hz0Val))
    have hp1Eq : p1 = vv := by
      exact M.natEmbed_inj (baseObj_injective M (hp1.symm.trans hz1E))
    have hp2Eq : p2 = Nat.pair 0 vv := by
      rw [← hp0Eq, ← hp1Eq, ← hpair]
    have hz2Eq : z2 = baseObj M (M.natEmbed p2) := by
      simpa only [env1, env2, env3, choraEvalTerm_var_zero] using hp2
    change higherMem M (ChoraEvalTerm M (var 0) hv0 x env3)
      (ChoraEvalTerm M (liftTerm 3 S) hLiftS x env3)
    have hvar0 : ChoraEvalTerm M (var 0) hv0 x env3 = z2 := by
      simp only [env1, env2, env3, choraEvalTerm_var_zero]
    have hSval : ChoraEvalTerm M (liftTerm 3 S) hLiftS x env3 =
        ChoraEvalTerm M S hS x env := by
      simp only [env1, env2, env3, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d S _ hS]
    rw [hvar0, hSval, hz2Eq, hp2Eq]
    exact hSemMem

private theorem precStepRule_eval
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {g : ℕ →. ℕ} {gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hge : GraphEval M g gg)
    {d : ℕ} {a S : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (precStepRule gg a S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av : ℕ)
    (haVal : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (precStepRule gg a S) h x env cEnv ↔
      ∀ (k k' v v' p q p' : ℕ),
        k' = k + 1 → p = Nat.pair k v →
        higherMem M (baseObj M (M.natEmbed p))
          (ChoraEvalTerm M S hS x env) →
        q = Nat.pair av p → v' ∈ g q →
        p' = Nat.pair k' v' →
        higherMem M (baseObj M (M.natEmbed p'))
          (ChoraEvalTerm M S hS x env) := by
  have hExp := h
  unfold precStepRule at hExp
  have hF1 := wf_forallF_body hExp
  have hF2 := wf_forallF_body hF1
  have hF3 := wf_forallF_body hF2
  have hF4 := wf_forallF_body hF3
  have hF5 := wf_forallF_body hF4
  have hF6 := wf_forallF_body hF5
  have hF7 := wf_forallF_body hF6
  have hAnt := wf_impF_left hF7
  have hCon := wf_impF_right hF7
  have hA0 := wf_andF_left hAnt
  have hR1 := wf_andF_right hAnt
  have hA1 := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hA2 := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hA3 := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hA4 := wf_andF_left hR4
  have hR5 := wf_andF_right hR4
  have hA5 := wf_andF_left hR5
  have hA6 := wf_andF_right hR5
  have hv0 : WellScopedChoraTerm (d + 7) (var 0) = true :=
    wellScoped_var (d := d + 7) (by omega)
  have hv1 : WellScopedChoraTerm (d + 7) (var 1) = true :=
    wellScoped_var (d := d + 7) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm (d + 7) (var 2) = true :=
    wellScoped_var (d := d + 7) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm (d + 7) (var 3) = true :=
    wellScoped_var (d := d + 7) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm (d + 7) (var 4) = true :=
    wellScoped_var (d := d + 7) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm (d + 7) (var 5) = true :=
    wellScoped_var (d := d + 7) (k := 5) (by omega)
  have hv6 : WellScopedChoraTerm (d + 7) (var 6) = true :=
    wellScoped_var (d := d + 7) (k := 6) (by omega)
  have hLiftA : WellScopedChoraTerm (d + 7) (liftTerm 7 a) = true :=
    wellScoped_liftTerm 7 ha
  have hLiftS : WellScopedChoraTerm (d + 7) (liftTerm 7 S) = true :=
    wellScoped_liftTerm 7 hS
  rw [choraEvalWith_proof_irrel M trPred (precStepRule gg a S) h hExp
    x env cEnv]
  unfold precStepRule
  rw [forallF_eval_canon M trPred _ hExp hF1 x env cEnv]
  constructor
  · intro hAll k k' v v' p q p' hk' hp hmemP hq hvv hp'
    let z0 : HigherObj M.Carrier := baseObj M (M.natEmbed k)
    let z1 : HigherObj M.Carrier := baseObj M (M.natEmbed k')
    let z2 : HigherObj M.Carrier := baseObj M (M.natEmbed v)
    let z3 : HigherObj M.Carrier := baseObj M (M.natEmbed v')
    let z4 : HigherObj M.Carrier := baseObj M (M.natEmbed p)
    let z5 : HigherObj M.Carrier := baseObj M (M.natEmbed q)
    let z6 : HigherObj M.Carrier := baseObj M (M.natEmbed p')
    let e1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv z0 env
    let e2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv z1 e1
    let e3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z2 e2
    let e4 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv z3 e3
    let e5 : Fin (d + 5) → HigherObj M.Carrier := choraPushEnv z4 e4
    let e6 : Fin (d + 6) → HigherObj M.Carrier := choraPushEnv z5 e5
    let e7 : Fin (d + 7) → HigherObj M.Carrier := choraPushEnv z6 e6
    have hInner0 := hAll z0
    rw [forallF_eval_canon M trPred _ hF1 hF2 x e1 cEnv] at hInner0
    have hInner1 := hInner0 z1
    rw [forallF_eval_canon M trPred _ hF2 hF3 x e2 cEnv] at hInner1
    have hInner2 := hInner1 z2
    rw [forallF_eval_canon M trPred _ hF3 hF4 x e3 cEnv] at hInner2
    have hInner3 := hInner2 z3
    rw [forallF_eval_canon M trPred _ hF4 hF5 x e4 cEnv] at hInner3
    have hInner4 := hInner3 z4
    rw [forallF_eval_canon M trPred _ hF5 hF6 x e5 cEnv] at hInner4
    have hInner5 := hInner4 z5
    rw [forallF_eval_canon M trPred _ hF6 hF7 x e6 cEnv] at hInner5
    have hInner6 := hInner5 z6
    have hImp := (impF_eval_canon M trPred _ _ hF7 hAnt hCon
      x e7 cEnv).1 hInner6
    have hVar6 : ChoraEvalTerm M (var 6) hv6 x e7 =
        baseObj M (M.natEmbed k) := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z0,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar5 : ChoraEvalTerm M (var 5) hv5 x e7 =
        baseObj M (M.natEmbed k') := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z1,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar4 : ChoraEvalTerm M (var 4) hv4 x e7 =
        baseObj M (M.natEmbed v) := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z2,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar3 : ChoraEvalTerm M (var 3) hv3 x e7 =
        baseObj M (M.natEmbed v') := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z3,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar2 : ChoraEvalTerm M (var 2) hv2 x e7 =
        baseObj M (M.natEmbed p) := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z4,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar1 : ChoraEvalTerm M (var 1) hv1 x e7 =
        baseObj M (M.natEmbed q) := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z5,
        choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar0 : ChoraEvalTerm M (var 0) hv0 x e7 =
        baseObj M (M.natEmbed p') := by
      simp only [e1, e2, e3, e4, e5, e6, e7, z6,
        choraEvalTerm_var_zero]
    have hLiftVal : ChoraEvalTerm M (liftTerm 7 a) hLiftA x e7 =
        baseObj M (M.natEmbed av) := by
      simp only [e1, e2, e3, e4, e5, e6, e7,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha, haVal]
    have h0E : ChoraEvalWith M trPred (stdNatF (var 6)) hA0 x e7 cEnv :=
      (stdNatF_eval M trPred (var 6) hA0 hv6 x e7 cEnv).2 ⟨k, hVar6⟩
    have h1E : ChoraEvalWith M trPred (succF (var 6) (var 5)) hA1
        x e7 cEnv :=
      (succF_eval_nat_rewrite M trPred (var 6) (var 5)
        (hu := hv6) (hv := hv5) (h := hA1) (a := x) (env := e7)
        (cEnv := cEnv) k hVar6).2 (by rw [hVar5, hk'])
    have h2E : ChoraEvalWith M trPred
        (natPairF (var 6) (var 4) (var 2)) hA2 x e7 cEnv :=
      (natPairF_eval_nat M trPred (var 6) (var 4) (var 2)
        hv6 hv4 hv2 hA2 x e7 cEnv k v p hVar6 hVar4 hVar2).2 hp.symm
    have h3E : ChoraEvalWith M trPred
        (.m (var 2) (liftTerm 7 S)) hA3 x e7 cEnv := by
      change higherMem M (ChoraEvalTerm M (var 2) hv2 x e7)
        (ChoraEvalTerm M (liftTerm 7 S) hLiftS x e7)
      have hSval : ChoraEvalTerm M (liftTerm 7 S) hLiftS x e7 =
          ChoraEvalTerm M S hS x env := by
        simp only [e1, e2, e3, e4, e5, e6, e7,
          choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d S _ hS]
      rw [hVar2, hSval]
      exact hmemP
    have h4E : ChoraEvalWith M trPred
        (natPairF (liftTerm 7 a) (var 2) (var 1)) hA4 x e7 cEnv :=
      (natPairF_eval_nat M trPred (liftTerm 7 a) (var 2) (var 1)
        hLiftA hv2 hv1 hA4 x e7 cEnv av p q hLiftVal hVar2 hVar1).2 hq.symm
    have h5E : ChoraEvalWith M trPred (gg (var 1) (var 3)) hA5
        x e7 cEnv :=
      (hge trPred (d := d + 7) (var 1) (var 3) hv1 hv3 hA5 x e7 cEnv).2
        ⟨q, v', hVar1, hVar3, hvv⟩
    have h6E : ChoraEvalWith M trPred
        (natPairF (var 5) (var 3) (var 0)) hA6 x e7 cEnv :=
      (natPairF_eval_nat M trPred (var 5) (var 3) (var 0)
        hv5 hv3 hv0 hA6 x e7 cEnv k' v' p' hVar5 hVar3 hVar0).2 hp'.symm
    have hAntE : ChoraEvalWith M trPred
        (andF (stdNatF (var 6)) _) hAnt x e7 cEnv := by
      apply (andF_eval_canonical M trPred _ _ (h := hAnt) hA0 hR1
        x e7 cEnv).2
      refine ⟨h0E, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hR1) hA1 hR2
        x e7 cEnv).2
      refine ⟨h1E, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hR2) hA2 hR3
        x e7 cEnv).2
      refine ⟨h2E, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hR3) hA3 hR4
        x e7 cEnv).2
      refine ⟨h3E, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hR4) hA4 hR5
        x e7 cEnv).2
      refine ⟨h4E, ?_⟩
      apply (andF_eval_canonical M trPred _ _ (h := hR5) hA5 hA6
        x e7 cEnv).2
      exact ⟨h5E, h6E⟩
    have hConE := hImp hAntE
    have hConMem := hConE
    simp only [ChoraEvalWith] at hConMem
    simpa only [e1, e2, e3, e4, e5, e6, e7, z6,
      choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d S _ hS] using hConMem
  · intro hSem y0
    let e1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y0 env
    rw [forallF_eval_canon M trPred _ hF1 hF2 x e1 cEnv]
    intro y1
    let e2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y1 e1
    rw [forallF_eval_canon M trPred _ hF2 hF3 x e2 cEnv]
    intro y2
    let e3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv y2 e2
    rw [forallF_eval_canon M trPred _ hF3 hF4 x e3 cEnv]
    intro y3
    let e4 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv y3 e3
    rw [forallF_eval_canon M trPred _ hF4 hF5 x e4 cEnv]
    intro y4
    let e5 : Fin (d + 5) → HigherObj M.Carrier := choraPushEnv y4 e4
    rw [forallF_eval_canon M trPred _ hF5 hF6 x e5 cEnv]
    intro y5
    let e6 : Fin (d + 6) → HigherObj M.Carrier := choraPushEnv y5 e5
    rw [forallF_eval_canon M trPred _ hF6 hF7 x e6 cEnv]
    intro y6
    let e7 : Fin (d + 7) → HigherObj M.Carrier := choraPushEnv y6 e6
    apply (impF_eval_canon M trPred _ _ hF7 hAnt hCon x e7 cEnv).2
    intro hAntE
    rcases (andF_eval_canonical M trPred _ _ (h := hAnt) hA0 hR1
      x e7 cEnv).1 hAntE with ⟨h0E, hR1E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hR1) hA1 hR2
      x e7 cEnv).1 hR1E with ⟨h1E, hR2E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hR2) hA2 hR3
      x e7 cEnv).1 hR2E with ⟨h2E, hR3E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hR3) hA3 hR4
      x e7 cEnv).1 hR3E with ⟨h3E, hR4E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hR4) hA4 hR5
      x e7 cEnv).1 hR4E with ⟨h4E, hR5E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hR5) hA5 hA6
      x e7 cEnv).1 hR5E with ⟨h5E, h6E⟩
    rcases (stdNatF_eval M trPred (var 6) hA0 hv6 x e7 cEnv).1 h0E with
      ⟨k, hkVar6⟩
    have hVar6 : ChoraEvalTerm M (var 6) hv6 x e7 = y0 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hy0 : y0 = baseObj M (M.natEmbed k) := by
      rw [← hVar6]
      exact hkVar6
    have hSuccVal := (succF_eval_nat_rewrite M trPred (var 6) (var 5)
      (hu := hv6) (hv := hv5) (h := hA1) (a := x) (env := e7)
      (cEnv := cEnv) k hkVar6).1 h1E
    have hVar5 : ChoraEvalTerm M (var 5) hv5 x e7 = y1 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hy1 : y1 = baseObj M (M.natEmbed (k + 1)) := by
      rw [← hVar5]
      exact hSuccVal
    rcases (natPairF_eval M trPred (var 6) (var 4) (var 2)
      hv6 hv4 hv2 hA2 x e7 cEnv).1 h2E with
      ⟨kv, vv, pv, hkv, hvvE, hpv, hkvp⟩
    have hkvEq : kv = k :=
      M.natEmbed_inj (baseObj_injective M (hkv.symm.trans hkVar6))
    have hkvpK : pv = Nat.pair k vv := by
      rw [← hkvEq]
      exact hkvp.symm
    have hVar4 : ChoraEvalTerm M (var 4) hv4 x e7 = y2 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hy2 : y2 = baseObj M (M.natEmbed vv) := by
      rw [← hVar4]
      exact hvvE
    have hVar2 : ChoraEvalTerm M (var 2) hv2 x e7 = y4 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hy4 : y4 = baseObj M (M.natEmbed pv) := by
      rw [← hVar2]
      exact hpv
    have hmemP0 := h3E
    simp only [ChoraEvalWith] at hmemP0
    have hLiftSval : ChoraEvalTerm M (liftTerm 7 S) hLiftS x e7 =
        ChoraEvalTerm M S hS x env := by
      simp only [e1, e2, e3, e4, e5, e6, e7,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d S _ hS]
    have hmemP : higherMem M (baseObj M (M.natEmbed pv))
        (ChoraEvalTerm M S hS x env) := by
      simpa only [hVar2, hy4, hLiftSval] using hmemP0
    rcases (natPairF_eval M trPred (liftTerm 7 a) (var 2) (var 1)
      hLiftA hv2 hv1 hA4 x e7 cEnv).1 h4E with
      ⟨av', p', q, hav, hp'E, hqE, hp'q⟩
    have hLiftAval : ChoraEvalTerm M (liftTerm 7 a) hLiftA x e7 =
        baseObj M (M.natEmbed av) := by
      simp only [e1, e2, e3, e4, e5, e6, e7,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha, haVal]
    have havEq : av' = av :=
      M.natEmbed_inj (baseObj_injective M (hav.symm.trans hLiftAval))
    have hp'Eq : p' = pv :=
      M.natEmbed_inj (baseObj_injective M (hp'E.symm.trans hpv))
    have hqEq : q = Nat.pair av pv := by
      rw [← havEq, ← hp'Eq]
      exact hp'q.symm
    rcases (hge trPred (d := d + 7) (var 1) (var 3) hv1 hv3 hA5
      x e7 cEnv).1 h5E with ⟨qg, v', hqgE, hv'E, hgvv⟩
    have hVar1 : ChoraEvalTerm M (var 1) hv1 x e7 = y5 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    have hqgEq : qg = q :=
      M.natEmbed_inj (baseObj_injective M (hqgE.symm.trans hqE))
    rw [hqgEq] at hgvv
    rcases (natPairF_eval M trPred (var 5) (var 3) (var 0)
      hv5 hv3 hv0 hA6 x e7 cEnv).1 h6E with
      ⟨k', v'', p', hk'E, hv''E, hp''E, hk'p'⟩
    have hk'Eq : k' = k + 1 :=
      M.natEmbed_inj (baseObj_injective M (hk'E.symm.trans hSuccVal))
    have hv'Eq : v'' = v' :=
      M.natEmbed_inj (baseObj_injective M (hv''E.symm.trans hv'E))
    have hk'p'val : p' = Nat.pair (k + 1) v' := by
      rw [← hk'Eq, ← hv'Eq]
      exact hk'p'.symm
    have hSemMem := hSem k (k + 1) vv v' pv q p' rfl hkvpK hmemP
      hqEq hgvv hk'p'val
    change higherMem M (ChoraEvalTerm M (var 0) hv0 x e7)
      (ChoraEvalTerm M (liftTerm 7 S) hLiftS x e7)
    have hVar0 : ChoraEvalTerm M (var 0) hv0 x e7 = y6 := by
      simp only [e1, e2, e3, e4, e5, e6, e7, choraEvalTerm_var_zero]
    have hy6 : y6 = baseObj M (M.natEmbed p') := by
      rw [← hVar0]
      exact hp''E
    rw [hVar0, hLiftSval, hy6]
    exact hSemMem

private def precGoodSet (M : UniverseModel.{u}) (f g : ℕ →. ℕ) (av : ℕ) :
    HigherObj M.Carrier :=
  ⟨1, ⟨0, fun u : M.Carrier =>
    ∃ k v : ℕ, v ∈ precRec f g av k ∧ u = M.natEmbed (Nat.pair k v)⟩⟩

private theorem precGoodSet_mem_iff (M : UniverseModel.{u})
    (f g : ℕ →. ℕ) (av k v : ℕ) :
    higherMem M (baseObj M (M.natEmbed (Nat.pair k v)))
        (precGoodSet M f g av) ↔ v ∈ precRec f g av k := by
  let P : M.Carrier → Prop := fun u =>
    ∃ k v : ℕ, v ∈ precRec f g av k ∧ u = M.natEmbed (Nat.pair k v)
  have hmem := higherMem_lift M (m := 0) (M.natEmbed (Nat.pair k v)) P
  change (higherMem M (baseObj M (M.natEmbed (Nat.pair k v)))
    (precGoodSet M f g av)) ↔ v ∈ precRec f g av k
  change (higherMem M ⟨0, M.natEmbed (Nat.pair k v)⟩
    ⟨0 + 1, ⟨0, P⟩⟩) ↔ v ∈ precRec f g av k
  rw [hmem]
  constructor
  · rintro ⟨k', v', hv', heq⟩
    have hpair := M.natEmbed_inj heq
    have hdecomp := Nat.pair_eq_pair.mp hpair
    have hk : k' = k := hdecomp.1.symm
    have hv : v' = v := hdecomp.2.symm
    simpa only [hk, hv] using hv'
  · intro hv
    exact ⟨k, v, hv, rfl⟩

private theorem prec_closure_iff (M : UniverseModel.{u})
    (f g : ℕ →. ℕ) (av nv yv : ℕ) :
    (∀ Sobj : HigherObj M.Carrier,
      (∀ v : ℕ, v ∈ f av →
        higherMem M (baseObj M (M.natEmbed (Nat.pair 0 v))) Sobj) →
      (∀ (k k' v v' p q p' : ℕ),
        k' = k + 1 → p = Nat.pair k v →
        higherMem M (baseObj M (M.natEmbed p)) Sobj →
        q = Nat.pair av p → v' ∈ g q →
        p' = Nat.pair k' v' →
        higherMem M (baseObj M (M.natEmbed p')) Sobj) →
      ∃ p : ℕ, Nat.pair nv yv = p ∧
        higherMem M (baseObj M (M.natEmbed p)) Sobj) ↔
      yv ∈ precRec f g av nv := by
  constructor
  · intro hClosure
    let Sobj := precGoodSet M f g av
    have hBase : ∀ v : ℕ, v ∈ f av →
        higherMem M (baseObj M (M.natEmbed (Nat.pair 0 v))) Sobj := by
      intro v hv
      exact (precGoodSet_mem_iff M f g av 0 v).2 (by simpa [precRec] using hv)
    have hStep : ∀ (k k' v v' p q p' : ℕ),
        k' = k + 1 → p = Nat.pair k v →
        higherMem M (baseObj M (M.natEmbed p)) Sobj →
        q = Nat.pair av p → v' ∈ g q →
        p' = Nat.pair k' v' →
        higherMem M (baseObj M (M.natEmbed p')) Sobj := by
      intro k k' v v' p q p' hk' hp hpS hq hvv hp'
      have hvk : v ∈ precRec f g av k := by
        rw [hp] at hpS
        exact (precGoodSet_mem_iff M f g av k v).1 hpS
      have hvG : v' ∈ g (Nat.pair av (Nat.pair k v)) := by
        rwa [hq, hp] at hvv
      have hvsucc : v' ∈ precRec f g av (k + 1) := by
        rw [mem_precRec_succ]
        exact ⟨v, hvk, hvG⟩
      have hvk' : v' ∈ precRec f g av k' := by
        simpa only [hk'] using hvsucc
      rw [hp']
      exact (precGoodSet_mem_iff M f g av k' v').2 hvk'
    rcases hClosure Sobj hBase hStep with ⟨p, hp, hpS⟩
    have hvp : yv ∈ precRec f g av nv := by
      have hpS' := hpS
      rw [← hp] at hpS'
      exact (precGoodSet_mem_iff M f g av nv yv).1 hpS'
    exact hvp
  · intro hyv Sobj hBase hStep
    have hall : ∀ k v : ℕ, v ∈ precRec f g av k →
        higherMem M (baseObj M (M.natEmbed (Nat.pair k v))) Sobj := by
      intro k
      induction k with
      | zero =>
          intro v hv
          have hfv : v ∈ f av := by simpa [precRec] using hv
          simpa [precRec] using hBase v hfv
      | succ k ih =>
          intro v hv
          rw [mem_precRec_succ] at hv
          rcases hv with ⟨u, hu, huv⟩
          have hmemU := ih u hu
          exact hStep k (k + 1) u v (Nat.pair k u)
            (Nat.pair av (Nat.pair k u)) (Nat.pair (k + 1) v)
            rfl rfl hmemU rfl huv rfl
    exact ⟨Nat.pair nv yv, rfl, hall nv yv hyv⟩

private theorem precGraphForm_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {f g : ℕ →. ℕ} {ff gg : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfe : GraphEval M f ff) (hge : GraphEval M g gg)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (precGraphForm ff gg x y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (precGraphForm ff gg x y) h a env cEnv ↔
      ∃ xv yv : ℕ,
        ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv) ∧
        ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv) ∧
        yv ∈ precRec f g (Nat.unpair xv).1 (Nat.unpair xv).2 := by
  have hExp := h
  unfold precGraphForm at hExp
  have hStdX := wf_andF_left hExp
  have hRest := wf_andF_right hExp
  have hStdY := wf_andF_left hRest
  have hExists1 := wf_andF_right hRest
  have hExists2 := wf_existsF_body hExists1
  have hInner := wf_existsF_body hExists2
  have hPairAN := wf_andF_left hInner
  have hForall := wf_andF_right hInner
  have hImp := wf_forallF_body hForall
  have hAnt := wf_impF_left hImp
  have hCon := wf_impF_right hImp
  have hBaseRule := wf_andF_left hAnt
  have hStepRule := wf_andF_right hAnt
  have hConExists := wf_existsF_body hCon
  have hConPair := wf_andF_left hConExists
  have hConMem := wf_andF_right hConExists
  have hv0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv0_4 : WellScopedChoraTerm (d + 4) (var 0) = true :=
    wellScoped_var (d := d + 4) (by omega)
  have hv1_4 : WellScopedChoraTerm (d + 4) (var 1) = true :=
    wellScoped_var (d := d + 4) (k := 1) (by omega)
  have hx2 : WellScopedChoraTerm (d + 2) (liftTerm 2 x) = true :=
    wellScoped_liftTerm 2 hx
  have hRuleA : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 hv1_2
  have hSvar : WellScopedChoraTerm (d + 3) (var 0) = true := hv0_3
  have hConsN : WellScopedChoraTerm (d + 4) (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 hv1_3
  have hYterm : WellScopedChoraTerm (d + 4) (liftTerm 4 y) = true :=
    wellScoped_liftTerm 4 hy
  rw [choraEvalWith_proof_irrel M trPred (precGraphForm ff gg x y) h hExp
    a env cEnv]
  unfold precGraphForm
  rw [andF_eval_canonical M trPred _ _ (h := hExp) hStdX hRest a env cEnv]
  rw [andF_eval_canonical M trPred _ _ (h := hRest) hStdY hExists1 a env cEnv]
  constructor
  · rintro ⟨hStdXE, hStdYE, hExists1E⟩
    rw [existsF_eval_canon M trPred _ hExists1 hExists2 a env cEnv] at hExists1E
    rcases hExists1E with ⟨aObj, haObjE⟩
    rw [existsF_eval_canon M trPred _ hExists2 hInner a
      (choraPushEnv aObj env) cEnv] at haObjE
    rcases haObjE with ⟨nObj, hnObjE⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv nObj (choraPushEnv aObj env)
    have hInnerParts := (andF_eval_canonical M trPred _ _ (h := hInner)
      hPairAN hForall a env2 cEnv).1 hnObjE
    rcases hInnerParts with ⟨hPairANE, hForallE⟩
    rcases (stdNatF_eval M trPred x hStdX hx a env cEnv).1 hStdXE with
      ⟨xv, hxval⟩
    rcases (stdNatF_eval M trPred y hStdY hy a env cEnv).1 hStdYE with
      ⟨yv, hyval⟩
    rcases (natPairF_eval M trPred (var 1) (var 0) (liftTerm 2 x)
      hv1_2 hv0_2 hx2 hPairAN a env2 cEnv).1 hPairANE with
      ⟨av, nv, pv, hAvE, hNvE, hPvE, hpairv⟩
    have hxLift2 : ChoraEvalTerm M (liftTerm 2 x) hx2 a env2 =
        baseObj M (M.natEmbed xv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d x _ hx, hxval]
    have hpvEq : pv = xv :=
      M.natEmbed_inj (baseObj_injective M (hPvE.symm.trans hxLift2))
    have haObjVal : aObj = baseObj M (M.natEmbed av) := by
      simpa only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        using hAvE
    have hnObjVal : nObj = baseObj M (M.natEmbed nv) := by
      simpa only [env2, choraEvalTerm_var_zero] using hNvE
    have hpairX : Nat.pair av nv = xv := by
      rwa [hpvEq] at hpairv
    have hClosure : ∀ Sobj : HigherObj M.Carrier,
        (∀ vv : ℕ, vv ∈ f av →
          higherMem M (baseObj M (M.natEmbed (Nat.pair 0 vv))) Sobj) →
        (∀ (k k' v v' p q p' : ℕ),
          k' = k + 1 → p = Nat.pair k v →
          higherMem M (baseObj M (M.natEmbed p)) Sobj →
          q = Nat.pair av p → v' ∈ g q →
          p' = Nat.pair k' v' →
          higherMem M (baseObj M (M.natEmbed p')) Sobj) →
        ∃ p : ℕ, Nat.pair nv yv = p ∧
          higherMem M (baseObj M (M.natEmbed p)) Sobj := by
      intro Sobj hBaseSem hStepSem
      let env3 : Fin (d + 3) → HigherObj M.Carrier :=
        choraPushEnv Sobj env2
      have hImpAt : ChoraEvalWith M trPred _ hImp a env3 cEnv :=
        (forallF_eval_canon M trPred _ hForall hImp a env2 cEnv).1 hForallE Sobj
      have hImpFunc := (impF_eval_canon M trPred _ _ hImp hAnt hCon
        a env3 cEnv).1 hImpAt
      have hRuleAVal : ChoraEvalTerm M (liftTerm 1 (var 1)) hRuleA
          a env3 = baseObj M (M.natEmbed av) := by
        simp only [env3, env2, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero, hAvE]
      have hSval : ChoraEvalTerm M (var 0) hSvar a env3 = Sobj := by
        simp only [env3, env2, choraEvalTerm_var_zero]
      have hBaseIff := precBaseRule_eval M trPred hfe hRuleA hSvar hBaseRule
        a env3 cEnv av hRuleAVal
      have hBaseIff' : ChoraEvalWith M trPred (precBaseRule ff (liftTerm 1 (var 1)) (var 0))
          hBaseRule a env3 cEnv ↔
            ∀ vv : ℕ, vv ∈ f av →
              higherMem M (baseObj M (M.natEmbed (Nat.pair 0 vv))) Sobj := by
        simpa only [hSval] using hBaseIff
      have hStepIff := precStepRule_eval M trPred hge hRuleA hSvar hStepRule
        a env3 cEnv av hRuleAVal
      have hStepIff' : ChoraEvalWith M trPred
          (precStepRule gg (liftTerm 1 (var 1)) (var 0)) hStepRule a env3 cEnv ↔
            ∀ (k k' v v' p q p' : ℕ),
              k' = k + 1 → p = Nat.pair k v →
              higherMem M (baseObj M (M.natEmbed p)) Sobj →
              q = Nat.pair av p → v' ∈ g q →
              p' = Nat.pair k' v' →
              higherMem M (baseObj M (M.natEmbed p')) Sobj := by
        simpa only [hSval] using hStepIff
      have hAntE : ChoraEvalWith M trPred _ hAnt a env3 cEnv := by
        apply (andF_eval_canonical M trPred _ _ (h := hAnt)
          hBaseRule hStepRule a env3 cEnv).2
        exact ⟨hBaseIff'.2 hBaseSem, hStepIff'.2 hStepSem⟩
      have hConE := hImpFunc hAntE
      rw [existsF_eval_canon M trPred _ hCon hConExists a env3 cEnv] at hConE
      rcases hConE with ⟨pObj, hBodyE⟩
      let env4 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv pObj env3
      have hBodyParts := (andF_eval_canonical M trPred _ _ (h := hConExists)
        hConPair hConMem a env4 cEnv).1 hBodyE
      rcases hBodyParts with ⟨hPairE, hMemE⟩
      rcases (natPairF_eval M trPred (liftTerm 1 (var 1)) (liftTerm 4 y) (var 0)
        hConsN hYterm hv0_4 hConPair a env4 cEnv).1 hPairE with
        ⟨nv', yv', pv', hNvE', hYvE', hPvE', hpair'⟩
      have hNVal : ChoraEvalTerm M (liftTerm 1 (var 1)) hConsN
          a env4 = baseObj M (M.natEmbed nv) := by
        simp only [env4, env3, env2, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero, hnObjVal]
      have hYVal : ChoraEvalTerm M (liftTerm 4 y) hYterm a env4 =
          baseObj M (M.natEmbed yv) := by
        simp only [env4, env3, env2, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      have hNvEq : nv' = nv :=
        M.natEmbed_inj (baseObj_injective M (hNvE'.symm.trans hNVal))
      have hYvEq : yv' = yv :=
        M.natEmbed_inj (baseObj_injective M (hYvE'.symm.trans hYVal))
      have hpObjVal : pObj = baseObj M (M.natEmbed pv') := by
        simpa only [env4, choraEvalTerm_var_zero] using hPvE'
      have hMemE' := hMemE
      simp only [ChoraEvalWith] at hMemE'
      have hMemS : higherMem M (baseObj M (M.natEmbed pv')) Sobj := by
        rw [← hpObjVal]
        simpa only [env4, env3, env2, choraEvalTerm_var_zero,
          choraEvalTerm_var_succ_auto] using hMemE'
      refine ⟨pv', ?_, hMemS⟩
      rw [← hNvEq, ← hYvEq]
      exact hpair'
    have hyMem : yv ∈ precRec f g av nv :=
      (prec_closure_iff M f g av nv yv).1 hClosure
    have hunpair : Nat.unpair xv = (av, nv) := by
      rw [← hpairX, Nat.unpair_pair]
    have hunpair1 : (Nat.unpair xv).1 = av := congrArg Prod.fst hunpair
    have hunpair2 : (Nat.unpair xv).2 = nv := congrArg Prod.snd hunpair
    refine ⟨xv, yv, hxval, hyval, ?_⟩
    rw [hunpair1, hunpair2]
    exact hyMem
  · rintro ⟨xv, yv, hxval, hyval, hyv⟩
    let av : ℕ := (Nat.unpair xv).1
    let nv : ℕ := (Nat.unpair xv).2
    let aObj : HigherObj M.Carrier := baseObj M (M.natEmbed av)
    let nObj : HigherObj M.Carrier := baseObj M (M.natEmbed nv)
    have hxPair : Nat.pair av nv = xv := by
      simpa only [av, nv] using Nat.pair_unpair xv
    have hyv' : yv ∈ precRec f g av nv := by
      simpa only [av, nv] using hyv
    have hStdXE : ChoraEvalWith M trPred (stdNatF x) hStdX a env cEnv :=
      (stdNatF_eval M trPred x hStdX hx a env cEnv).2 ⟨xv, hxval⟩
    have hStdYE : ChoraEvalWith M trPred (stdNatF y) hStdY a env cEnv :=
      (stdNatF_eval M trPred y hStdY hy a env cEnv).2 ⟨yv, hyval⟩
    refine ⟨hStdXE, hStdYE, ?_⟩
    rw [existsF_eval_canon M trPred _ hExists1 hExists2 a env cEnv]
    refine ⟨aObj, ?_⟩
    rw [existsF_eval_canon M trPred _ hExists2 hInner a
      (choraPushEnv aObj env) cEnv]
    refine ⟨nObj, ?_⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv nObj (choraPushEnv aObj env)
    apply (andF_eval_canonical M trPred _ _ (h := hInner)
      hPairAN hForall a env2 cEnv).2
    constructor
    · have hv1Val : ChoraEvalTerm M (var 1) hv1_2 a env2 =
          baseObj M (M.natEmbed av) := by
        simp only [env2, aObj, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero]
      have hv0Val : ChoraEvalTerm M (var 0) hv0_2 a env2 =
          baseObj M (M.natEmbed nv) := by
        simp only [env2, nObj, choraEvalTerm_var_zero]
      have hxLift : ChoraEvalTerm M (liftTerm 2 x) hx2 a env2 =
          baseObj M (M.natEmbed xv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      exact (natPairF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 x)
        hv1_2 hv0_2 hx2 hPairAN a env2 cEnv av nv xv
        hv1Val hv0Val hxLift).2 hxPair
    · rw [forallF_eval_canon M trPred _ hForall hImp a env2 cEnv]
      intro Sobj
      apply (impF_eval_canon M trPred _ _ hImp hAnt hCon
        a (choraPushEnv Sobj env2) cEnv).2
      intro hAntE
      let env3 : Fin (d + 3) → HigherObj M.Carrier :=
        choraPushEnv Sobj env2
      have hAntParts := (andF_eval_canonical M trPred _ _ (h := hAnt)
        hBaseRule hStepRule a env3 cEnv).1 hAntE
      rcases hAntParts with ⟨hBaseRuleE, hStepRuleE⟩
      have hRuleAVal : ChoraEvalTerm M (liftTerm 1 (var 1)) hRuleA
          a env3 = baseObj M (M.natEmbed av) := by
        simp only [env3, env2, aObj, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero]
      have hSval : ChoraEvalTerm M (var 0) hSvar a env3 = Sobj := by
        simp only [env3, env2, choraEvalTerm_var_zero]
      have hBaseIff := precBaseRule_eval M trPred hfe hRuleA hSvar hBaseRule
        a env3 cEnv av hRuleAVal
      have hBaseIff' : ChoraEvalWith M trPred (precBaseRule ff (liftTerm 1 (var 1)) (var 0))
          hBaseRule a env3 cEnv ↔
            ∀ vv : ℕ, vv ∈ f av →
              higherMem M (baseObj M (M.natEmbed (Nat.pair 0 vv))) Sobj := by
        simpa only [hSval] using hBaseIff
      have hStepIff := precStepRule_eval M trPred hge hRuleA hSvar hStepRule
        a env3 cEnv av hRuleAVal
      have hStepIff' : ChoraEvalWith M trPred
          (precStepRule gg (liftTerm 1 (var 1)) (var 0)) hStepRule a env3 cEnv ↔
            ∀ (k k' v v' p q p' : ℕ),
              k' = k + 1 → p = Nat.pair k v →
              higherMem M (baseObj M (M.natEmbed p)) Sobj →
              q = Nat.pair av p → v' ∈ g q →
              p' = Nat.pair k' v' →
              higherMem M (baseObj M (M.natEmbed p')) Sobj := by
        simpa only [hSval] using hStepIff
      have hClosure := (prec_closure_iff M f g av nv yv).2 hyv'
      rcases hClosure Sobj (hBaseIff'.1 hBaseRuleE) (hStepIff'.1 hStepRuleE) with
        ⟨p, hp, hmem⟩
      rw [existsF_eval_canon M trPred _ hCon hConExists a env3 cEnv]
      refine ⟨baseObj M (M.natEmbed p), ?_⟩
      let env4 : Fin (d + 4) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M (M.natEmbed p)) env3
      apply (andF_eval_canonical M trPred _ _ (h := hConExists)
        hConPair hConMem a env4 cEnv).2
      constructor
      · have hNVal : ChoraEvalTerm M (liftTerm 1 (var 1)) hConsN
            a env4 = baseObj M (M.natEmbed nv) := by
          simp only [env4, env3, env2, nObj, choraEvalTerm_liftTerm_succ,
            choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_var_succ_auto,
            choraEvalTerm_var_zero]
        have hYVal : ChoraEvalTerm M (liftTerm 4 y) hYterm a env4 =
            baseObj M (M.natEmbed yv) := by
          simp only [env4, env3, env2, choraEvalTerm_liftTerm_succ,
            choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d y _ hy, hyval]
        have hPVal : ChoraEvalTerm M (var 0) hv0_4 a env4 =
            baseObj M (M.natEmbed p) := by
          simp only [env4, choraEvalTerm_var_zero]
        exact (natPairF_eval_nat M trPred (liftTerm 1 (var 1)) (liftTerm 4 y) (var 0)
          hConsN hYterm hv0_4 hConPair a env4 cEnv nv yv p
          hNVal hYVal hPVal).2 hp
      · change higherMem M (ChoraEvalTerm M (var 0) hv0_4 a env4)
          (ChoraEvalTerm M (var 1) hv1_4 a env4)
        rw [show ChoraEvalTerm M (var 0) hv0_4 a env4 =
            baseObj M (M.natEmbed p) from by
          simp only [env4, choraEvalTerm_var_zero]]
        rw [show ChoraEvalTerm M (var 1) hv1_4 a env4 = Sobj from by
          simp only [env4, env3, env2, choraEvalTerm_var_succ_auto,
            choraEvalTerm_var_zero]]
        exact hmem

private theorem choraGraphDefinable_prec (M : UniverseModel.{u})
    {f g : ℕ →. ℕ} (hf : ChoraGraphDefinable M f)
    (hg : ChoraGraphDefinable M g) :
    ChoraGraphDefinable M
      (Nat.unpaired fun a n =>
        Nat.rec (f a)
          (fun y IH => do
            let i ← IH
            g (Nat.pair a (Nat.pair y i)))
          n) := by
  rw [prec_unpaired_eq]
  rcases hf with ⟨ff, hfws, hfno, hfe⟩
  rcases hg with ⟨gg, hgws, hgno, hge⟩
  refine ⟨fun x y => precGraphForm ff gg x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact precGraphForm_wellScoped hfws hgws hx hy
  · intro x y
    exact precGraphForm_noTr hfno hgno x y
  · intro trPred d x y hx hy h a env cEnv
    exact precGraphForm_eval M trPred hfe hge hx hy h a env cEnv

/-! ## Unbounded search -/

private def rfindPosF (ff : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 1))
      (andF (zeroF (var 0)) (ff (var 1) (var 0)))))

private def rfindNegF (ff : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 y)))
    (existsF (existsF
      (andF (natPairF (liftTerm 3 x) (var 2) (var 1))
        (andF (stdNatF (var 0))
          (andF (notF (zeroF (var 0))) (ff (var 1) (var 0))))))))

private def rfindGraphForm (ff : ChoraTerm → ChoraTerm → ChoraFormula)
    (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (andF (stdNatF y)
    (andF (rfindPosF ff x y) (rfindNegF ff x y)))

private theorem rfindGraphForm_wellScoped
    {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfws : ∀ {d : ℕ} {x y : ChoraTerm},
      WellScopedChoraTerm d x = true → WellScopedChoraTerm d y = true →
      WellScopedChora d 0 (ff x y) = true)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (rfindGraphForm ff x y) = true := by
  have hv0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hv0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv2_3 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  unfold rfindGraphForm rfindPosF rfindNegF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply andF_wellScoped
  · exact stdNatF_wellScoped hy
  apply andF_wellScoped
  · apply existsF_wellScoped
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact natPairF_wellScoped
        (wellScoped_liftTerm 2 hx) (wellScoped_liftTerm 2 hy) hv1_2
    apply andF_wellScoped
    · exact zeroF_wellScoped hv0_2
    · exact hfws hv1_2 hv0_2
  · apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped hv0_1
      · exact natLtF_wellScoped hv0_1 (wellScoped_liftTerm 1 hy)
    · apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact natPairF_wellScoped
          (wellScoped_liftTerm 3 hx) hv2_3 hv1_3
      apply andF_wellScoped
      · exact stdNatF_wellScoped hv0_3
      apply andF_wellScoped
      · exact notF_wellScoped (zeroF_wellScoped hv0_3)
      · exact hfws hv1_3 hv0_3

private theorem rfindGraphForm_noTr
    {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfno : ∀ x y, noTr (ff x y) = true) (x y : ChoraTerm) :
    noTr (rfindGraphForm ff x y) = true := by
  unfold rfindGraphForm rfindPosF rfindNegF
  simp [noTr, andF, existsF, forallF, impF, notF, stdNatF_noTr,
    natPairF_noTr, zeroF_noTr, natLtF_noTr, hfno]

private theorem rfindPosF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {f : ℕ →. ℕ} {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfe : GraphEval M f ff)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (rfindPosF ff x y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv yv : ℕ)
    (hxval : ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv))
    (hyval : ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv)) :
    ChoraEvalWith M trPred (rfindPosF ff x y) h a env cEnv ↔
      0 ∈ f (Nat.pair xv yv) := by
  have hExp := h
  unfold rfindPosF at hExp
  have hEx2 := wf_existsF_body hExp
  have hBody := wf_existsF_body hEx2
  have hPair := wf_andF_left hBody
  have hTail := wf_andF_right hBody
  have hZero := wf_andF_left hTail
  have hFF := wf_andF_right hTail
  have hv0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hLiftX2 : WellScopedChoraTerm (d + 2) (liftTerm 2 x) = true :=
    wellScoped_liftTerm 2 hx
  have hLiftY2 : WellScopedChoraTerm (d + 2) (liftTerm 2 y) = true :=
    wellScoped_liftTerm 2 hy
  rw [choraEvalWith_proof_irrel M trPred (rfindPosF ff x y) h hExp
    a env cEnv]
  unfold rfindPosF
  rw [existsF_eval_canon M trPred _ hExp hEx2 a env cEnv]
  constructor
  · rintro ⟨codeObj, hCodeE⟩
    rw [existsF_eval_canon M trPred _ hEx2 hBody a
      (choraPushEnv codeObj env) cEnv] at hCodeE
    rcases hCodeE with ⟨zeroObj, hBodyE⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv zeroObj (choraPushEnv codeObj env)
    rcases (andF_eval_canonical M trPred _ _ (h := hBody) hPair hTail
      a env2 cEnv).1 hBodyE with ⟨hPairE, hTailE⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hTail) hZero hFF
      a env2 cEnv).1 hTailE with ⟨hZeroE, hFFE⟩
    have hxLift : ChoraEvalTerm M (liftTerm 2 x) hLiftX2 a env2 =
        baseObj M (M.natEmbed xv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d x _ hx, hxval]
    have hyLift : ChoraEvalTerm M (liftTerm 2 y) hLiftY2 a env2 =
        baseObj M (M.natEmbed yv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d y _ hy, hyval]
    rcases (natPairF_eval M trPred (liftTerm 2 x) (liftTerm 2 y) (var 1)
      hLiftX2 hLiftY2 hv1_2 hPair a env2 cEnv).1 hPairE with
      ⟨xv', yv', cv, hxE, hyE, hcvE, hpair⟩
    have hxvEq : xv' = xv :=
      M.natEmbed_inj (baseObj_injective M (hxE.symm.trans hxLift))
    have hyvEq : yv' = yv :=
      M.natEmbed_inj (baseObj_injective M (hyE.symm.trans hyLift))
    have hpair' : Nat.pair xv yv = cv := by
      simpa only [hxvEq, hyvEq] using hpair
    have hZeroVal := (zeroF_eval M trPred (var 0) hZero hv0_2
      a env2 cEnv).1 hZeroE
    have hZeroObj : zeroObj = baseObj M (M.natEmbed 0) := by
      simpa only [env2, choraEvalTerm_var_zero] using hZeroVal
    rcases (hfe trPred (d := d + 2) (var 1) (var 0) hv1_2 hv0_2 hFF
      a env2 cEnv).1 hFFE with ⟨fvx, fvy, hfvxE, hfvyE, hfMem⟩
    have hfvxEq : fvx = cv :=
      M.natEmbed_inj (baseObj_injective M (hfvxE.symm.trans hcvE))
    have hfvyEq : fvy = 0 := by
      have hz : ChoraEvalTerm M (var 0) hv0_2 a env2 =
          baseObj M (M.natEmbed 0) := by
        simpa only [env2, choraEvalTerm_var_zero] using hZeroObj
      exact M.natEmbed_inj (baseObj_injective M (hfvyE.symm.trans hz))
    have hmem0 : 0 ∈ f cv := by
      rw [← hfvxEq, ← hfvyEq]
      exact hfMem
    rwa [← hpair'] at hmem0
  · intro h0
    let codeObj : HigherObj M.Carrier :=
      baseObj M (M.natEmbed (Nat.pair xv yv))
    let zeroObj : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    refine ⟨codeObj, ?_⟩
    rw [existsF_eval_canon M trPred _ hEx2 hBody a
      (choraPushEnv codeObj env) cEnv]
    refine ⟨zeroObj, ?_⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv zeroObj (choraPushEnv codeObj env)
    apply (andF_eval_canonical M trPred _ _ (h := hBody) hPair hTail
      a env2 cEnv).2
    constructor
    · have hxLift : ChoraEvalTerm M (liftTerm 2 x) hLiftX2 a env2 =
          baseObj M (M.natEmbed xv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      have hyLift : ChoraEvalTerm M (liftTerm 2 y) hLiftY2 a env2 =
          baseObj M (M.natEmbed yv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d y _ hy, hyval]
      have hcvVal : ChoraEvalTerm M (var 1) hv1_2 a env2 =
          baseObj M (M.natEmbed (Nat.pair xv yv)) := by
        simp only [env2, codeObj, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero]
      exact (natPairF_eval_nat M trPred (liftTerm 2 x) (liftTerm 2 y) (var 1)
        hLiftX2 hLiftY2 hv1_2 hPair a env2 cEnv xv yv (Nat.pair xv yv)
        hxLift hyLift hcvVal).2 rfl
    · apply (andF_eval_canonical M trPred _ _ (h := hTail) hZero hFF
        a env2 cEnv).2
      constructor
      · have hzVal : ChoraEvalTerm M (var 0) hv0_2 a env2 =
            baseObj M (M.natEmbed 0) := by
          simp only [env2, zeroObj, choraEvalTerm_var_zero]
        exact (zeroF_eval_nat_eq M trPred (var 0) (ht := hv0_2) (h := hZero)
          (a := a) (env := env2) (cEnv := cEnv) 0 hzVal).2 rfl
      · have hcvVal : ChoraEvalTerm M (var 1) hv1_2 a env2 =
            baseObj M (M.natEmbed (Nat.pair xv yv)) := by
          simp only [env2, codeObj, choraEvalTerm_var_succ_auto,
            choraEvalTerm_var_zero]
        have hzVal : ChoraEvalTerm M (var 0) hv0_2 a env2 =
            baseObj M (M.natEmbed 0) := by
          simp only [env2, zeroObj, choraEvalTerm_var_zero]
        exact (hfe trPred (d := d + 2) (var 1) (var 0) hv1_2 hv0_2 hFF
          a env2 cEnv).2
          ⟨Nat.pair xv yv, 0, hcvVal, hzVal, h0⟩

private theorem rfindNegF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {f : ℕ →. ℕ} {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfe : GraphEval M f ff)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (rfindNegF ff x y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv yv : ℕ)
    (hxval : ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv))
    (hyval : ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv)) :
    ChoraEvalWith M trPred (rfindNegF ff x y) h a env cEnv ↔
      ∀ k : ℕ, k < yv → ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair xv k) := by
  have hExp := h
  unfold rfindNegF at hExp
  have hImp := wf_forallF_body hExp
  have hAnt := wf_impF_left hImp
  have hCon := wf_impF_right hImp
  have hAntNat := wf_andF_left hAnt
  have hAntLt := wf_andF_right hAnt
  have hConEx2 := wf_existsF_body hCon
  have hConBody := wf_existsF_body hConEx2
  have hPairXK := wf_andF_left hConBody
  have hTail := wf_andF_right hConBody
  have hStdM := wf_andF_left hTail
  have hTail2 := wf_andF_right hTail
  have hNotZero := wf_andF_left hTail2
  have hFF := wf_andF_right hTail2
  have hv0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hLiftY1 : WellScopedChoraTerm (d + 1) (liftTerm 1 y) = true :=
    wellScoped_liftTerm 1 hy
  have hv0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv2_3 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hLiftX3 : WellScopedChoraTerm (d + 3) (liftTerm 3 x) = true :=
    wellScoped_liftTerm 3 hx
  rw [choraEvalWith_proof_irrel M trPred (rfindNegF ff x y) h hExp
    a env cEnv]
  unfold rfindNegF
  rw [forallF_eval_canon M trPred _ hExp hImp a env cEnv]
  constructor
  · intro hForall k hk
    let kObj : HigherObj M.Carrier := baseObj M (M.natEmbed k)
    let envK : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv kObj env
    have hImpAt : ChoraEvalWith M trPred _ hImp a envK cEnv := hForall kObj
    have hImpFunc := (impF_eval_canon M trPred _ _ hImp hAnt hCon
      a envK cEnv).1 hImpAt
    have hVar0 : ChoraEvalTerm M (var 0) hv0_1 a envK =
        baseObj M (M.natEmbed k) := by
      simp only [envK, kObj, choraEvalTerm_var_zero]
    have hLiftY : ChoraEvalTerm M (liftTerm 1 y) hLiftY1 a envK =
        baseObj M (M.natEmbed yv) := by
      simp only [envK, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d y _ hy, hyval]
    have hStdNatE : ChoraEvalWith M trPred (stdNatF (var 0)) hAntNat
        a envK cEnv :=
      (stdNatF_eval M trPred (var 0) hAntNat hv0_1 a envK cEnv).2 ⟨k, hVar0⟩
    have hLtE : ChoraEvalWith M trPred
        (natLtF (var 0) (liftTerm 1 y)) hAntLt a envK cEnv :=
      (natLtF_eval_nat M trPred (var 0) (liftTerm 1 y) hAntLt hv0_1 hLiftY1
        a envK cEnv k yv hVar0 hLiftY).2 hk
    have hAntE : ChoraEvalWith M trPred _ hAnt a envK cEnv :=
      (andF_eval_canonical M trPred _ _ (h := hAnt) hAntNat hAntLt
        a envK cEnv).2 ⟨hStdNatE, hLtE⟩
    have hConE := hImpFunc hAntE
    rw [existsF_eval_canon M trPred _ hCon hConEx2 a envK cEnv] at hConE
    rcases hConE with ⟨pObj, hCon2E⟩
    rw [existsF_eval_canon M trPred _ hConEx2 hConBody a
      (choraPushEnv pObj envK) cEnv] at hCon2E
    rcases hCon2E with ⟨mObj, hBodyE⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv pObj envK
    set env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv mObj env2
    rcases (andF_eval_canonical M trPred _ _ (h := hConBody) hPairXK hTail
      a env3 cEnv).1 hBodyE with ⟨hPairE, hTailE⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hTail) hStdM hTail2
      a env3 cEnv).1 hTailE with ⟨hStdME, hTail2E⟩
    rcases (andF_eval_canonical M trPred _ _ (h := hTail2) hNotZero hFF
      a env3 cEnv).1 hTail2E with ⟨hNotZeroE, hFFE⟩
    rcases (stdNatF_eval M trPred (var 0) hStdM hv0_3 a env3 cEnv).1 hStdME with
      ⟨m, hVar0m⟩
    have hmObjVal : mObj = baseObj M (M.natEmbed m) := by
      simpa only [env3, choraEvalTerm_var_zero] using hVar0m
    have hNotZero' : ¬ ChoraEvalWith M trPred (zeroF (var 0)) hNotZero
        a env3 cEnv := by
      simpa only [notF, ChoraEvalWith] using hNotZeroE
    have hm0 : m ≠ 0 := by
      intro hm0
      apply hNotZero'
      exact (zeroF_eval_nat_eq M trPred (var 0) (ht := hv0_3) (h := hNotZero)
        (a := a) (env := env3) (cEnv := cEnv) m hVar0m).2 hm0
    have hxLift : ChoraEvalTerm M (liftTerm 3 x) hLiftX3 a env3 =
        baseObj M (M.natEmbed xv) := by
      simp only [env3, env2, envK, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d x _ hx, hxval]
    have hVar2 : ChoraEvalTerm M (var 2) hv2_3 a env3 =
        baseObj M (M.natEmbed k) := by
      simp only [env3, env2, envK, kObj, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero]
    rcases (natPairF_eval M trPred (liftTerm 3 x) (var 2) (var 1)
      hLiftX3 hv2_3 hv1_3 hPairXK a env3 cEnv).1 hPairE with
      ⟨xv', kv', pv, hxv'E, hkv'E, hpvE, hpairxk⟩
    have hxvEq : xv' = xv :=
      M.natEmbed_inj (baseObj_injective M (hxv'E.symm.trans hxLift))
    have hkvEq : kv' = k :=
      M.natEmbed_inj (baseObj_injective M (hkv'E.symm.trans hVar2))
    have hpairxk' : Nat.pair xv k = pv := by
      simpa only [hxvEq, hkvEq] using hpairxk
    have hpObjVal : pObj = baseObj M (M.natEmbed pv) := by
      simpa only [env3, env2, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hpvE
    rcases (hfe trPred (d := d + 3) (var 1) (var 0) hv1_3 hv0_3 hFF
      a env3 cEnv).1 hFFE with ⟨fvx, fvy, hfvxE, hfvyE, hfMem⟩
    have hfvxEq : fvx = pv :=
      M.natEmbed_inj (baseObj_injective M (hfvxE.symm.trans hpvE))
    have hfvyEq : fvy = m :=
      M.natEmbed_inj (baseObj_injective M (hfvyE.symm.trans hVar0m))
    have hmem : m ∈ f pv := by
      rw [← hfvxEq, ← hfvyEq]
      exact hfMem
    refine ⟨m, hm0, ?_⟩
    rwa [← hpairxk'] at hmem
  · intro hSem kObj
    let envK : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv kObj env
    apply (impF_eval_canon M trPred _ _ hImp hAnt hCon a envK cEnv).2
    intro hAntE
    rcases (andF_eval_canonical M trPred _ _ (h := hAnt) hAntNat hAntLt
      a envK cEnv).1 hAntE with ⟨hStdE, hLtE⟩
    rcases (stdNatF_eval M trPred (var 0) hAntNat hv0_1 a envK cEnv).1 hStdE with
      ⟨k, hVar0⟩
    have hkObjVal : kObj = baseObj M (M.natEmbed k) := by
      simpa only [envK, choraEvalTerm_var_zero] using hVar0
    have hLiftYVal : ChoraEvalTerm M (liftTerm 1 y) hLiftY1 a envK =
        baseObj M (M.natEmbed yv) := by
      simp only [envK, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d y _ hy, hyval]
    have hklt : k < yv :=
      (natLtF_eval_nat M trPred (var 0) (liftTerm 1 y) hAntLt hv0_1 hLiftY1
        a envK cEnv k yv hVar0 hLiftYVal).1 hLtE
    rcases hSem k hklt with ⟨m, hm0, hm⟩
    let pObj : HigherObj M.Carrier :=
      baseObj M (M.natEmbed (Nat.pair xv k))
    let mObj : HigherObj M.Carrier := baseObj M (M.natEmbed m)
    rw [existsF_eval_canon M trPred _ hCon hConEx2 a envK cEnv]
    refine ⟨pObj, ?_⟩
    rw [existsF_eval_canon M trPred _ hConEx2 hConBody a
      (choraPushEnv pObj envK) cEnv]
    refine ⟨mObj, ?_⟩
    set env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv pObj envK
    set env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv mObj env2
    apply (andF_eval_canonical M trPred _ _ (h := hConBody) hPairXK hTail
      a env3 cEnv).2
    constructor
    · have hxLift : ChoraEvalTerm M (liftTerm 3 x) hLiftX3 a env3 =
          baseObj M (M.natEmbed xv) := by
        simp only [env3, env2, envK, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d x _ hx, hxval]
      have hVar2 : ChoraEvalTerm M (var 2) hv2_3 a env3 =
          baseObj M (M.natEmbed k) := by
        simp only [env3, env2, envK, hkObjVal, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero]
      have hVar1 : ChoraEvalTerm M (var 1) hv1_3 a env3 =
          baseObj M (M.natEmbed (Nat.pair xv k)) := by
        simp only [env3, env2, pObj, choraEvalTerm_var_succ_auto,
          choraEvalTerm_var_zero]
      exact (natPairF_eval_nat M trPred (liftTerm 3 x) (var 2) (var 1)
        hLiftX3 hv2_3 hv1_3 hPairXK a env3 cEnv xv k (Nat.pair xv k)
        hxLift hVar2 hVar1).2 rfl
    · apply (andF_eval_canonical M trPred _ _ (h := hTail) hStdM hTail2
        a env3 cEnv).2
      constructor
      · have hVar0m : ChoraEvalTerm M (var 0) hv0_3 a env3 =
            baseObj M (M.natEmbed m) := by
          simp only [env3, mObj, choraEvalTerm_var_zero]
        exact (stdNatF_eval M trPred (var 0) hStdM hv0_3 a env3 cEnv).2
          ⟨m, hVar0m⟩
      · apply (andF_eval_canonical M trPred _ _ (h := hTail2) hNotZero hFF
          a env3 cEnv).2
        constructor
        · have hVar0m : ChoraEvalTerm M (var 0) hv0_3 a env3 =
              baseObj M (M.natEmbed m) := by
            simp only [env3, mObj, choraEvalTerm_var_zero]
          intro hzeroE
          exact hm0 ((zeroF_eval_nat_eq M trPred (var 0) (ht := hv0_3)
            (h := hNotZero) (a := a) (env := env3) (cEnv := cEnv) m hVar0m).1
              hzeroE)
        · have hVar0m : ChoraEvalTerm M (var 0) hv0_3 a env3 =
              baseObj M (M.natEmbed m) := by
            simp only [env3, mObj, choraEvalTerm_var_zero]
          have hVar1 : ChoraEvalTerm M (var 1) hv1_3 a env3 =
              baseObj M (M.natEmbed (Nat.pair xv k)) := by
            simp only [env3, env2, pObj, choraEvalTerm_var_succ_auto,
              choraEvalTerm_var_zero]
          exact (hfe trPred (d := d + 3) (var 1) (var 0) hv1_3 hv0_3 hFF
            a env3 cEnv).2
            ⟨Nat.pair xv k, m, hVar1, hVar0m, hm⟩

private theorem rfindGraphForm_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {f : ℕ →. ℕ} {ff : ChoraTerm → ChoraTerm → ChoraFormula}
    (hfe : GraphEval M f ff)
    {d : ℕ} {x y : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (rfindGraphForm ff x y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (rfindGraphForm ff x y) h a env cEnv ↔
      ∃ xv yv : ℕ,
        ChoraEvalTerm M x hx a env = baseObj M (M.natEmbed xv) ∧
        ChoraEvalTerm M y hy a env = baseObj M (M.natEmbed yv) ∧
        0 ∈ f (Nat.pair xv yv) ∧
        ∀ k : ℕ, k < yv → ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair xv k) := by
  have hExp := h
  unfold rfindGraphForm at hExp
  have hStdX := wf_andF_left hExp
  have hRest := wf_andF_right hExp
  have hStdY := wf_andF_left hRest
  have hRest2 := wf_andF_right hRest
  have hPos := wf_andF_left hRest2
  have hNeg := wf_andF_right hRest2
  rw [choraEvalWith_proof_irrel M trPred (rfindGraphForm ff x y) h hExp
    a env cEnv]
  unfold rfindGraphForm
  rw [andF_eval_canonical M trPred _ _ (h := hExp) hStdX hRest a env cEnv]
  rw [andF_eval_canonical M trPred _ _ (h := hRest) hStdY hRest2 a env cEnv]
  rw [andF_eval_canonical M trPred _ _ (h := hRest2) hPos hNeg a env cEnv]
  constructor
  · rintro ⟨hStdXE, hStdYE, hPosE, hNegE⟩
    rcases (stdNatF_eval M trPred x hStdX hx a env cEnv).1 hStdXE with
      ⟨xv, hxval⟩
    rcases (stdNatF_eval M trPred y hStdY hy a env cEnv).1 hStdYE with
      ⟨yv, hyval⟩
    have h0 := (rfindPosF_eval M trPred hfe hx hy hPos a env cEnv xv yv
      hxval hyval).1 hPosE
    have hk := (rfindNegF_eval M trPred hfe hx hy hNeg a env cEnv xv yv
      hxval hyval).1 hNegE
    exact ⟨xv, yv, hxval, hyval, h0, hk⟩
  · rintro ⟨xv, yv, hxval, hyval, h0, hk⟩
    have hStdXE : ChoraEvalWith M trPred (stdNatF x) hStdX a env cEnv :=
      (stdNatF_eval M trPred x hStdX hx a env cEnv).2 ⟨xv, hxval⟩
    have hStdYE : ChoraEvalWith M trPred (stdNatF y) hStdY a env cEnv :=
      (stdNatF_eval M trPred y hStdY hy a env cEnv).2 ⟨yv, hyval⟩
    have hPosE : ChoraEvalWith M trPred (rfindPosF ff x y) hPos a env cEnv :=
      (rfindPosF_eval M trPred hfe hx hy hPos a env cEnv xv yv
        hxval hyval).2 h0
    have hNegE : ChoraEvalWith M trPred (rfindNegF ff x y) hNeg a env cEnv :=
      (rfindNegF_eval M trPred hfe hx hy hNeg a env cEnv xv yv
        hxval hyval).2 hk
    exact ⟨hStdXE, hStdYE, hPosE, hNegE⟩

private theorem mem_rfind_graph_iff (f : ℕ →. ℕ) (a n : ℕ) :
    n ∈ Nat.rfind (fun k => (fun m => decide (m = 0)) <$> f (Nat.pair a k)) ↔
      0 ∈ f (Nat.pair a n) ∧
        ∀ k < n, ∃ m : ℕ, m ≠ 0 ∧ m ∈ f (Nat.pair a k) := by
  rw [Nat.mem_rfind (p := fun k => (fun m => decide (m = 0)) <$>
    f (Nat.pair a k))]
  constructor
  · rintro ⟨ht, hf⟩
    constructor
    · have ht' := ht
      rw [Part.map_eq_map] at ht'
      rw [Part.mem_map_iff] at ht'
      rcases ht' with ⟨m, hm, hdec⟩
      have hm0 : m = 0 := by simpa using hdec
      simpa [hm0] using hm
    · intro k hk
      have hfalse := hf hk
      rw [Part.map_eq_map] at hfalse
      rw [Part.mem_map_iff] at hfalse
      rcases hfalse with ⟨m, hm, hdec⟩
      refine ⟨m, ?_, hm⟩
      intro hm0
      subst hm0
      simp at hdec
  · rintro ⟨h0, hk⟩
    constructor
    · rw [Part.map_eq_map]
      rw [Part.mem_map_iff]
      exact ⟨0, h0, by simp⟩
    · intro k hklt
      rcases hk k hklt with ⟨m, hm0, hm⟩
      rw [Part.map_eq_map]
      rw [Part.mem_map_iff]
      exact ⟨m, hm, by simp [hm0]⟩

private theorem choraGraphDefinable_rfind (M : UniverseModel.{u})
    {f : ℕ →. ℕ} (hf : ChoraGraphDefinable M f) :
    ChoraGraphDefinable M
      (fun a => Nat.rfind fun n =>
        (fun m => decide (m = 0)) <$> f (Nat.pair a n)) := by
  rcases hf with ⟨ff, hfws, hfno, hfe⟩
  refine ⟨fun x y => rfindGraphForm ff x y, ?_, ?_, ?_⟩
  · intro d x y hx hy
    exact rfindGraphForm_wellScoped hfws hx hy
  · intro x y
    exact rfindGraphForm_noTr hfno x y
  · intro trPred d x y hx hy h a env cEnv
    rw [rfindGraphForm_eval M trPred hfe hx hy h a env cEnv]
    constructor
    · rintro ⟨xv, yv, hxval, hyval, h0, hk⟩
      exact ⟨xv, yv, hxval, hyval,
        (mem_rfind_graph_iff f xv yv).2 ⟨h0, hk⟩⟩
    · rintro ⟨xv, yv, hxval, hyval, hm⟩
      rcases (mem_rfind_graph_iff f xv yv).1 hm with ⟨h0, hk⟩
      exact ⟨xv, yv, hxval, hyval, h0, hk⟩

/-- Every function accepted by Mathlib's `Nat.Partrec` has a `noTr` Chora
graph definition over every `UniverseModel`. -/
theorem partrec_choraGraphDefinable (M : UniverseModel.{u})
    {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ChoraGraphDefinable M f := by
  induction hf with
  | zero => exact choraGraphDefinable_zero M
  | succ => exact choraGraphDefinable_succ M
  | left => exact choraGraphDefinable_left M
  | right => exact choraGraphDefinable_right M
  | pair hf hg ihf ihg => exact choraGraphDefinable_pair M ihf ihg
  | comp hf hg ihf ihg => exact choraGraphDefinable_comp M ihf ihg
  | prec hf hg ihf ihg => exact choraGraphDefinable_prec M ihf ihg
  | rfind hf ihf => exact choraGraphDefinable_rfind M ihf
