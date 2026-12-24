/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSeqF

/-!
# Symbol codes at the combinator barrier

The thirteen `OrigSymbol` constructors are recognized through their four
entries in `symTuple`: the length-four sequence is valid and its four constant
positions are fixed by `origSeqElemAtConstR` relations.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

noncomputable def origSeqElemAtConstR.{u} (idx : ℕ) : ChoraRel2.{u}
    (fun s v : ℕ => v = (s + 1).factorization (nthPrime (idx + 1))) :=
  rel2Iff (relExists3to2.{u} (rel3And padicSuccR.{u}
    (rel1Of3Right (relConst (nthPrime (idx + 1)))))) (fun s v => by
    constructor
    · rintro ⟨p, hpad, hp⟩
      rcases hpad with ⟨m, hm, _, _, hv⟩
      rw [hp, hm] at hv
      exact hv
    · intro hv
      exact ⟨nthPrime (idx + 1),
        ⟨⟨s + 1, rfl, nthPrime_prime (idx + 1), by omega, hv⟩, rfl⟩⟩)

noncomputable def seqElemConstR.{u} (idx val : ℕ) : ChoraRel1.{u}
    (fun s : ℕ => (s + 1).factorization (nthPrime (idx + 1)) = val) :=
  rel1Iff (relExists2to1.{u} (rel2And (origSeqElemAtConstR.{u} idx)
    (rel1Of2Right (relConst val)))) (fun s => by
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv.symm
    · intro hv; exact ⟨val, hv.symm, rfl⟩)

noncomputable def elemAtIdxR.{u} (idx : ℕ) : ChoraRel2.{u}
    (fun v s : ℕ => v = (s + 1).factorization (nthPrime (idx + 1))) :=
  rel2Swap (origSeqElemAtConstR.{u} idx)

noncomputable def origSymTuple4R.{u} : ChoraRel1.{u}
    (fun s : ℕ => ∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) :=
  rel1Iff (relExists2to1.{u} (rel2And origSeqValidR.{u}
    (rel1Of2Right (relConst 4)))) (fun s => by
    constructor
    · rintro ⟨h, ha, hh⟩
      rcases ha with ⟨a, rfl, rfl⟩
      exact ⟨a, hh, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨4, ⟨a, ha, rfl⟩, rfl⟩)

noncomputable abbrev origSymTuple4F.{u} := origSymTuple4R.{u}

noncomputable def origSymConstTagR.{u} (tag : ℕ) : ChoraRel1.{u}
    (fun s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = tag ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
      (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 0) :=
  rel1And origSymTuple4R.{u}
    (rel1And (seqElemConstR.{u} 0 tag)
      (rel1And (seqElemConstR.{u} 1 0)
        (rel1And (seqElemConstR.{u} 2 0) (seqElemConstR.{u} 3 0))))

noncomputable abbrev origSymBotR.{u} := origSymConstTagR.{u} 0
noncomputable abbrev origSymImpR.{u} := origSymConstTagR.{u} 1
noncomputable abbrev origSymNegR.{u} := origSymConstTagR.{u} 2
noncomputable abbrev origSymExR.{u} := origSymConstTagR.{u} 3
noncomputable abbrev origSymLpR.{u} := origSymConstTagR.{u} 4
noncomputable abbrev origSymRpR.{u} := origSymConstTagR.{u} 5

noncomputable def origSymConstR.{u} : ChoraRel2.{u}
    (fun i s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 6 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 0 ∧
      i = (s + 1).factorization (nthPrime (2 + 1)) ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 0) :=
  rel2And (rel1Of2Right origSymTuple4R.{u})
    (rel2And (rel1Of2Right (seqElemConstR.{u} 0 6))
      (rel2And (rel1Of2Right (seqElemConstR.{u} 1 0))
        (rel2And (elemAtIdxR.{u} 2) (rel1Of2Right (seqElemConstR.{u} 3 0)))))

noncomputable def origSymVarR.{u} : ChoraRel2.{u}
    (fun i s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 7 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 1 ∧
      i = (s + 1).factorization (nthPrime (2 + 1)) ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 0) :=
  rel2And (rel1Of2Right origSymTuple4R.{u})
    (rel2And (rel1Of2Right (seqElemConstR.{u} 0 7))
      (rel2And (rel1Of2Right (seqElemConstR.{u} 1 1))
        (rel2And (elemAtIdxR.{u} 2) (rel1Of2Right (seqElemConstR.{u} 3 0)))))

noncomputable def origSymUnivR.{u} : ChoraRel1.{u}
    (fun s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 2 ∧
      (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 1) :=
  rel1And origSymTuple4R.{u}
    (rel1And (seqElemConstR.{u} 0 8)
      (rel1And (seqElemConstR.{u} 1 2)
        (rel1And (seqElemConstR.{u} 2 0) (seqElemConstR.{u} 3 1))))

noncomputable def origSymThetaR.{u} : ChoraRel1.{u}
    (fun s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 3 ∧
      (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 1) :=
  rel1And origSymTuple4R.{u}
    (rel1And (seqElemConstR.{u} 0 8)
      (rel1And (seqElemConstR.{u} 1 3)
        (rel1And (seqElemConstR.{u} 2 0) (seqElemConstR.{u} 3 1))))

noncomputable def origSymMemR.{u} : ChoraRel1.{u}
    (fun s : ℕ => (∃ a : List ℕ, a.length = 4 ∧ s = origEncode a) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 9 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 5 ∧
      (s + 1).factorization (nthPrime (2 + 1)) = 0 ∧
      (s + 1).factorization (nthPrime (3 + 1)) = 2) :=
  rel1And origSymTuple4R.{u}
    (rel1And (seqElemConstR.{u} 0 9)
      (rel1And (seqElemConstR.{u} 1 5)
        (rel1And (seqElemConstR.{u} 2 0) (seqElemConstR.{u} 3 2))))

noncomputable def origSymFuncR.{u} : ChoraRel3.{u}
    (fun i a s : ℕ => (∃ l : List ℕ, l.length = 4 ∧ s = origEncode l) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 8 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 4 ∧
      i = (s + 1).factorization (nthPrime (2 + 1)) ∧
      a = (s + 1).factorization (nthPrime (3 + 1))) :=
  rel3And (rel1Of3Right origSymTuple4R.{u})
    (rel3And (rel1Of3Right (seqElemConstR.{u} 0 8))
      (rel3And (rel1Of3Right (seqElemConstR.{u} 1 4))
        (rel3And (rel2Of3ConstMid (elemAtIdxR.{u} 2))
          (rel2Of3ConstLeft (elemAtIdxR.{u} 3)))))

noncomputable def origSymRelR.{u} : ChoraRel3.{u}
    (fun i a s : ℕ => (∃ l : List ℕ, l.length = 4 ∧ s = origEncode l) ∧
      (s + 1).factorization (nthPrime (0 + 1)) = 9 ∧
      (s + 1).factorization (nthPrime (1 + 1)) = 6 ∧
      i = (s + 1).factorization (nthPrime (2 + 1)) ∧
      a = (s + 1).factorization (nthPrime (3 + 1))) :=
  rel3And (rel1Of3Right origSymTuple4R.{u})
    (rel3And (rel1Of3Right (seqElemConstR.{u} 0 9))
      (rel3And (rel1Of3Right (seqElemConstR.{u} 1 6))
        (rel3And (rel2Of3ConstMid (elemAtIdxR.{u} 2))
          (rel2Of3ConstLeft (elemAtIdxR.{u} 3)))))
