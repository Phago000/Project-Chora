/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinDefs

/-!
# Auxiliary evaluation lemmas for the least-closure graph
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Objective lookup read semantically. -/
def MkLookupSem (G code tree : HigherObj zfModel.Carrier) : Prop :=
  ∃ k : ℕ, ∃ y : ZFSet.{0},
    code = baseObj zfModel (zfModel.natEmbed k) ∧
      tree = baseObj zfModel y ∧ EnvLookupSem zfModel G k y

/-- Semantic closure under the binary-variable constructors `.e`, `.m`, `.tr`. -/
def MkAstMinBinVar (codeTag treeTag : ℕ) (G : HigherObj zfModel.Carrier) : Prop :=
  ∀ k₁ k₂ : ℕ, EnvLookupSem zfModel G
    (1 + Nat.pair codeTag (Nat.pair k₁ k₂))
    (sdPair (vnNat.{0} treeTag)
      (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂))))

/-- Semantic closure under the `.mc` constructor. -/
def MkAstMinMC (G : HigherObj zfModel.Carrier) : Prop :=
  ∀ kv ki : ℕ, EnvLookupSem zfModel G
    (1 + Nat.pair 4 (Nat.pair ki kv))
    (sdPair (vnNat.{0} 2) (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki)))

/-- Semantic closure under a unary constructor `.n`, `.q`, or `.qc`. -/
def MkAstMinUnary (codeTag treeTag : ℕ) (G : HigherObj zfModel.Carrier) : Prop :=
  ∀ c : ℕ, ∀ z : ZFSet.{0}, EnvLookupSem zfModel G c z →
    EnvLookupSem zfModel G (1 + Nat.pair codeTag c) (sdPair (vnNat.{0} treeTag) z)

/-- Semantic closure under the conjunction constructor `.c`. -/
def MkAstMinC (G : HigherObj zfModel.Carrier) : Prop :=
  ∀ c₁ c₂ : ℕ, ∀ z₁ z₂ : ZFSet.{0},
    EnvLookupSem zfModel G c₁ z₁ → EnvLookupSem zfModel G c₂ z₂ →
      EnvLookupSem zfModel G
        (1 + Nat.pair 7 (Nat.pair c₁ c₂))
        (sdPair (vnNat.{0} 4) (sdPair z₁ z₂))

/-- One push does not affect evaluation of a lifted term. -/
theorem eval_liftTerm_one {d : ℕ} (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (x y : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier) :
    ChoraEvalTerm zfModel (liftTerm 1 t) (wellScoped_liftTerm 1 ht) x (choraPushEnv y env) =
      ChoraEvalTerm zfModel t ht x env := by
  rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 t y x env _]
  rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) t _ x env]

/-- Two pushes do not affect evaluation of a term lifted by two. -/
theorem eval_liftTerm_two {d : ℕ} (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (x y1 y2 : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier) :
    ChoraEvalTerm zfModel (liftTerm 2 t) (wellScoped_liftTerm 2 ht) x
        (choraPushEnv y2 (choraPushEnv y1 env)) =
      ChoraEvalTerm zfModel t ht x env := by
  rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 t y2 x (choraPushEnv y1 env) _]
  rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 t y1 x env _]
  rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) t _ x env]
