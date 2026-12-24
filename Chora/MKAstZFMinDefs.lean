/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFWrappers

/-!
# Least-closure presentation of the mirrored MK syntax graph

The natural-code tags and Kuratowski-tree tags are independent.  For example,
`.tr` uses natural tag 5 and tree tag 7.  The binary consequence helper hence
takes both tags and takes the code payload and tree payload separately, which
also covers `.mc`, whose two payload coordinates are in opposite orders.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The variable of a natural number in the mirrored MK variable coding. -/
def sdVarOfNat : ℕ → SDVar
  | 0 => .x
  | k + 1 => .b (SDIdx.ofNat k)

@[simp] theorem sdVarNat_sdVarOfNat (k : ℕ) : sdVarNat (sdVarOfNat k) = k := by
  cases k with
  | zero => rfl
  | succ k => simp [sdVarOfNat, sdVarNat, SDIdx.toNat_ofNat]

/-- Two-existential binary constructor consequence with independent tags. -/
def mkAstBinConseqF (codeTag treeTag : ℕ) (ca cb ta tb G : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (mkAstNatBinF codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1))
      (andF (mkAstZFConstPair2F treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0))
        (envLookupF (liftTerm 2 G) (var 1) (var 0)))))

/-- Consequence for the `.e`, `.m`, and `.tr` constructor rules. -/
def mkAstBinVarConseqF (codeTag treeTag : ℕ) (v₁ v₂ G : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (mkAstVarF (liftTerm 2 v₁) (var 1))
      (andF (mkAstVarF (liftTerm 2 v₂) (var 0))
        (mkAstBinConseqF codeTag treeTag (liftTerm 2 v₁) (liftTerm 2 v₂)
          (var 1) (var 0) (liftTerm 2 G)))))

/-- Body of a binary-variable constructor rule. -/
def mkAstBinVarBodyF (codeTag treeTag : ℕ) (v₁ v₂ G : ChoraTerm) : ChoraFormula :=
  impF (andF (stdNatF v₁) (stdNatF v₂)) (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G)

/-- A binary-variable constructor rule with two universal quantifiers. -/
def mkAstBinVarRuleF (codeTag treeTag : ℕ) (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (mkAstBinVarBodyF codeTag treeTag (var 1) (var 0) (liftTerm 2 G)))

/-- Consequence for the class-membership constructor `.mc`. -/
def mkAstMCConseqF (codeTag treeTag : ℕ) (v i G : ChoraTerm) : ChoraFormula :=
  existsF
    (andF (mkAstVarF (liftTerm 1 v) (var 0))
      (mkAstBinConseqF codeTag treeTag (liftTerm 1 i) (liftTerm 1 v)
        (var 0) (liftTerm 1 i) (liftTerm 1 G)))

/-- Body of the `.mc` constructor rule. -/
def mkAstMCBodyF (codeTag treeTag : ℕ) (v i G : ChoraTerm) : ChoraFormula :=
  impF (andF (stdNatF v) (stdNatF i)) (mkAstMCConseqF codeTag treeTag v i G)

/-- The `.mc` constructor rule. -/
def mkAstMCRuleF (codeTag treeTag : ℕ) (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (mkAstMCBodyF codeTag treeTag (var 1) (var 0) (liftTerm 2 G)))

/-- Consequence for a unary constructor. -/
def mkAstUnaryConseqF (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (mkAstNatUnaryF codeTag (liftTerm 2 c₁) (var 1))
      (andF (mkAstZFConstUnaryF treeTag (liftTerm 2 z₁) (var 0))
        (envLookupF (liftTerm 2 G) (var 1) (var 0)))))

/-- Body of a unary constructor rule. -/
def mkAstUnaryBodyF (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm) : ChoraFormula :=
  impF (andF (stdNatF c₁) (andF (baseF z₁) (envLookupF G c₁ z₁)))
    (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G)

/-- A unary constructor rule. -/
def mkAstUnaryRuleF (codeTag treeTag : ℕ) (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (mkAstUnaryBodyF codeTag treeTag (var 1) (var 0) (liftTerm 2 G)))

/-- Body of the conjunction constructor rule `.c`. -/
def mkAstCBodyF (codeTag treeTag : ℕ) (c₁ z₁ c₂ z₂ G : ChoraTerm) : ChoraFormula :=
  impF
    (andF (andF (stdNatF c₁) (andF (baseF z₁) (envLookupF G c₁ z₁)))
      (andF (stdNatF c₂) (andF (baseF z₂) (envLookupF G c₂ z₂))))
    (mkAstBinConseqF codeTag treeTag c₁ c₂ z₁ z₂ G)

/-- Inner two quantifiers of the `.c` rule. -/
def mkAstCInnerF (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm) : ChoraFormula :=
  forallF (forallF
    (mkAstCBodyF codeTag treeTag (liftTerm 2 c₁) (liftTerm 2 z₁)
      (var 1) (var 0) (liftTerm 2 G)))

/-- The `.c` constructor rule, with four quantifiers split into two pairs. -/
def mkAstCRuleF (codeTag treeTag : ℕ) (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (mkAstCInnerF codeTag treeTag (var 1) (var 0) (liftTerm 2 G)))

/-- The eight constructor rules of the least graph closure. -/
def mkAstMinClosedF (G : ChoraTerm) : ChoraFormula :=
  andF (mkAstBinVarRuleF 0 0 G)
    (andF (mkAstBinVarRuleF 1 1 G)
      (andF (mkAstBinVarRuleF 5 7 G)
        (andF (mkAstMCRuleF 4 2 G)
          (andF (mkAstUnaryRuleF 6 3 G)
            (andF (mkAstUnaryRuleF 8 5 G)
              (andF (mkAstUnaryRuleF 9 6 G) (mkAstCRuleF 7 4 G)))))))

/-- The canonical graph object: all decoded MK formulas paired with their trees. -/
noncomputable def mkAstCanonG : HigherObj zfModel.Carrier :=
  ⟨1, ⟨2, fun P => ∃ φ : SDMKFormula,
    P = kPair (vnNat.{0} (sdMkAstNat φ)) (sdMkAstZF φ)⟩⟩

/-- Full object-language graph value: every minimal closed graph contains the pair. -/
def mkAstZFF (c z : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c)
    (andF (baseF z)
      (forallF (impF (mkAstMinClosedF (var 0))
        (envLookupF (var 0) (liftTerm 1 c) (liftTerm 1 z)))))
