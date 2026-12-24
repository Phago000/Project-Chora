/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFPair

/-!
# Constructor helpers for the mirrored MK syntax graph

The five helper formulas below are the atomic syntactic ingredients used by
the least-closure presentation of the MK syntax graph.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Natural-code and Kuratowski-tree pair of a mirrored MK variable. -/
def mkAstVarF (n v : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) <|
    andF (baseF v) <|
      orF
        (andF (zeroF n)
          (existsF (andF (constNatF 0 (var 0))
            (zfPairF (liftTerm 1 v) (var 0) (var 0)))))
        (existsF (andF (succF (var 0) (liftTerm 1 n))
          (existsF (andF (constNatF 1 (var 0))
            (zfPairF (liftTerm 2 v) (var 0) (var 1))))))

/-- A tagged binary natural code `1 + pair tag (pair a b)`. -/
def mkAstNatBinF (tag : ℕ) (a b out : ChoraTerm) : ChoraFormula :=
  existsF (existsF (existsF
    (andF (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2))
      (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out)))))))

/-- A tagged unary natural code `1 + pair tag a`. -/
def mkAstNatUnaryF (tag : ℕ) (a out : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (constNatF tag (var 1))
      (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
        (succF (var 0) (liftTerm 2 out)))))

/-- A tagged binary Kuratowski tree `pair (vnNat tag) (pair a b)`. -/
def mkAstZFConstPair2F (tag : ℕ) (a b out : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (constNatF tag (var 1))
      (andF (zfPairF (var 0) (liftTerm 2 a) (liftTerm 2 b))
        (zfPairF (liftTerm 2 out) (var 1) (var 0)))))

/-- A tagged unary Kuratowski tree `pair (vnNat tag) a`. -/
def mkAstZFConstUnaryF (tag : ℕ) (a out : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF tag (var 0))
    (zfPairF (liftTerm 1 out) (var 0) (liftTerm 1 a)))
