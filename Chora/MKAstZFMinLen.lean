/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinDefs

/-!
# Compositional length bounds for the mirrored MK syntax graph
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

theorem mkAstVarF_len_le (n v : ChoraTerm) :
    (mkAstVarF n v).len ≤
      10000000 * ((encodeChoraTerm n).length + (encodeChoraTerm v).length) +
        1000000000 := by
  have hstd := stdNatF_len_le n
  have hbase := baseF_len_le v
  have hzero := zeroF_len_le n
  have h0 := var_len 0
  have h1 := var_len 1
  have hc0 := constNatF_len_le 0 (var 0)
  have hc1 := constNatF_len_le 1 (var 0)
  have hp1 := zfPairF_len_le (liftTerm 1 v) (var 0) (var 0)
  have hp2 := zfPairF_len_le (liftTerm 2 v) (var 0) (var 1)
  have hs := succF_len_le (var 0) (liftTerm 1 n)
  have hln := liftTerm_len_le 1 n
  have hl1 := liftTerm_len_le 1 v
  have hl2 := liftTerm_len_le 2 v
  simp only [mkAstVarF, andF_len, orF_len, existsF_len]
  omega

theorem mkAstNatBinF_len_le (tag : ℕ) (a b out : ChoraTerm) :
    (mkAstNatBinF tag a b out).len ≤
      100000000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm out).length) + 1000 * tag + 1000000000 := by
  have hnp1 := natPairF_len_le (liftTerm 3 a) (liftTerm 3 b) (var 2)
  have hnp2 := natPairF_len_le (var 1) (var 2) (var 0)
  have hc := constNatF_len_le tag (var 1)
  have hs := succF_len_le (var 0) (liftTerm 3 out)
  have hla := liftTerm_len_le 3 a
  have hlb := liftTerm_len_le 3 b
  have hlo := liftTerm_len_le 3 out
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  simp only [mkAstNatBinF, existsF_len, andF_len]
  omega

theorem mkAstNatUnaryF_len_le (tag : ℕ) (a out : ChoraTerm) :
    (mkAstNatUnaryF tag a out).len ≤
      100000000 * ((encodeChoraTerm a).length + (encodeChoraTerm out).length) +
        1000 * tag + 1000000000 := by
  have hc := constNatF_len_le tag (var 1)
  have hp := natPairF_len_le (var 1) (liftTerm 2 a) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 2 out)
  have hla := liftTerm_len_le 2 a
  have hlo := liftTerm_len_le 2 out
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstNatUnaryF, existsF_len, andF_len]
  omega

theorem mkAstZFConstPair2F_len_le (tag : ℕ) (a b out : ChoraTerm) :
    (mkAstZFConstPair2F tag a b out).len ≤
      100000000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm out).length) + 1000 * tag + 1000000000 := by
  have hc := constNatF_len_le tag (var 1)
  have hp1 := zfPairF_len_le (var 0) (liftTerm 2 a) (liftTerm 2 b)
  have hp2 := zfPairF_len_le (liftTerm 2 out) (var 1) (var 0)
  have hla := liftTerm_len_le 2 a
  have hlb := liftTerm_len_le 2 b
  have hlo := liftTerm_len_le 2 out
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstZFConstPair2F, existsF_len, andF_len]
  omega

theorem mkAstZFConstUnaryF_len_le (tag : ℕ) (a out : ChoraTerm) :
    (mkAstZFConstUnaryF tag a out).len ≤
      100000000 * ((encodeChoraTerm a).length + (encodeChoraTerm out).length) +
        1000 * tag + 1000000000 := by
  have hc := constNatF_len_le tag (var 0)
  have hp := zfPairF_len_le (liftTerm 1 out) (var 0) (liftTerm 1 a)
  have hlo := liftTerm_len_le 1 out
  have hla := liftTerm_len_le 1 a
  have h0 := var_len 0
  simp only [mkAstZFConstUnaryF, existsF_len, andF_len]
  omega

theorem mkAstBinConseqF_len_le (codeTag treeTag : ℕ)
    (ca cb ta tb G : ChoraTerm) :
    (mkAstBinConseqF codeTag treeTag ca cb ta tb G).len ≤
      10000000000 * ((encodeChoraTerm ca).length + (encodeChoraTerm cb).length +
        (encodeChoraTerm ta).length + (encodeChoraTerm tb).length +
        (encodeChoraTerm G).length) +
        1000000 * (codeTag + treeTag) + 100000000000 := by
  have hnb := mkAstNatBinF_len_le codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1)
  have hzp := mkAstZFConstPair2F_len_le treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0)
  have hl := envLookupF_len_le (liftTerm 2 G) (var 1) (var 0)
  have hca := liftTerm_len_le 2 ca
  have hcb := liftTerm_len_le 2 cb
  have hta := liftTerm_len_le 2 ta
  have htb := liftTerm_len_le 2 tb
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstBinConseqF, existsF_len, andF_len]
  omega

theorem mkAstBinVarConseqF_len_le (codeTag treeTag : ℕ)
    (v₁ v₂ G : ChoraTerm) :
    (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G).len ≤
      1000000000000 * ((encodeChoraTerm v₁).length + (encodeChoraTerm v₂).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 10000000000000 := by
  have hv₁ := mkAstVarF_len_le (liftTerm 2 v₁) (var 1)
  have hv₂ := mkAstVarF_len_le (liftTerm 2 v₂) (var 0)
  have hc := mkAstBinConseqF_len_le codeTag treeTag
    (liftTerm 2 v₁) (liftTerm 2 v₂) (var 1) (var 0) (liftTerm 2 G)
  have hl1 := liftTerm_len_le 2 v₁
  have hl2 := liftTerm_len_le 2 v₂
  have hlG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstBinVarConseqF, existsF_len, andF_len]
  omega

theorem mkAstBinVarBodyF_len_le (codeTag treeTag : ℕ)
    (v₁ v₂ G : ChoraTerm) :
    (mkAstBinVarBodyF codeTag treeTag v₁ v₂ G).len ≤
      10000000000000 * ((encodeChoraTerm v₁).length + (encodeChoraTerm v₂).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 100000000000000 := by
  have hs1 := stdNatF_len_le v₁
  have hs2 := stdNatF_len_le v₂
  have hc := mkAstBinVarConseqF_len_le codeTag treeTag v₁ v₂ G
  simp only [mkAstBinVarBodyF, impF_len, andF_len]
  omega

theorem mkAstBinVarRuleF_len_le (codeTag treeTag : ℕ) (G : ChoraTerm) :
    (mkAstBinVarRuleF codeTag treeTag G).len ≤
      100000000000000 * (encodeChoraTerm G).length +
        100000000 * (codeTag + treeTag) + 1000000000000000 := by
  have hb := mkAstBinVarBodyF_len_le codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
  have hl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstBinVarRuleF, forallF_len]
  omega

theorem mkAstMCConseqF_len_le (codeTag treeTag : ℕ) (v i G : ChoraTerm) :
    (mkAstMCConseqF codeTag treeTag v i G).len ≤
      1000000000000 * ((encodeChoraTerm v).length + (encodeChoraTerm i).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 10000000000000 := by
  have hv := mkAstVarF_len_le (liftTerm 1 v) (var 0)
  have hc := mkAstBinConseqF_len_le codeTag treeTag
    (liftTerm 1 i) (liftTerm 1 v) (var 0) (liftTerm 1 i) (liftTerm 1 G)
  have hlv := liftTerm_len_le 1 v
  have hli := liftTerm_len_le 1 i
  have hlG := liftTerm_len_le 1 G
  have h0 := var_len 0
  simp only [mkAstMCConseqF, existsF_len, andF_len]
  omega

theorem mkAstMCBodyF_len_le (codeTag treeTag : ℕ) (v i G : ChoraTerm) :
    (mkAstMCBodyF codeTag treeTag v i G).len ≤
      10000000000000 * ((encodeChoraTerm v).length + (encodeChoraTerm i).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 100000000000000 := by
  have hs1 := stdNatF_len_le v
  have hs2 := stdNatF_len_le i
  have hc := mkAstMCConseqF_len_le codeTag treeTag v i G
  simp only [mkAstMCBodyF, impF_len, andF_len]
  omega

theorem mkAstMCRuleF_len_le (codeTag treeTag : ℕ) (G : ChoraTerm) :
    (mkAstMCRuleF codeTag treeTag G).len ≤
      100000000000000 * (encodeChoraTerm G).length +
        100000000 * (codeTag + treeTag) + 1000000000000000 := by
  have hb := mkAstMCBodyF_len_le codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
  have hl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstMCRuleF, forallF_len]
  omega

theorem mkAstUnaryConseqF_len_le (codeTag treeTag : ℕ)
    (c₁ z₁ G : ChoraTerm) :
    (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G).len ≤
      10000000000 * ((encodeChoraTerm c₁).length + (encodeChoraTerm z₁).length +
        (encodeChoraTerm G).length) +
        1000000 * (codeTag + treeTag) + 100000000000 := by
  have hn := mkAstNatUnaryF_len_le codeTag (liftTerm 2 c₁) (var 1)
  have hz := mkAstZFConstUnaryF_len_le treeTag (liftTerm 2 z₁) (var 0)
  have hl := envLookupF_len_le (liftTerm 2 G) (var 1) (var 0)
  have hc := liftTerm_len_le 2 c₁
  have hz1 := liftTerm_len_le 2 z₁
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstUnaryConseqF, existsF_len, andF_len]
  omega

theorem mkAstUnaryBodyF_len_le (codeTag treeTag : ℕ)
    (c₁ z₁ G : ChoraTerm) :
    (mkAstUnaryBodyF codeTag treeTag c₁ z₁ G).len ≤
      100000000000 * ((encodeChoraTerm c₁).length + (encodeChoraTerm z₁).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 1000000000000 := by
  have hs := stdNatF_len_le c₁
  have hb := baseF_len_le z₁
  have hl := envLookupF_len_le G c₁ z₁
  have hc := mkAstUnaryConseqF_len_le codeTag treeTag c₁ z₁ G
  simp only [mkAstUnaryBodyF, impF_len, andF_len]
  omega

theorem mkAstUnaryRuleF_len_le (codeTag treeTag : ℕ) (G : ChoraTerm) :
    (mkAstUnaryRuleF codeTag treeTag G).len ≤
      1000000000000 * (encodeChoraTerm G).length +
        100000000 * (codeTag + treeTag) + 100000000000000 := by
  have hb := mkAstUnaryBodyF_len_le codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
  have hl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstUnaryRuleF, forallF_len]
  omega

theorem mkAstCBodyF_len_le (codeTag treeTag : ℕ)
    (c₁ z₁ c₂ z₂ G : ChoraTerm) :
    (mkAstCBodyF codeTag treeTag c₁ z₁ c₂ z₂ G).len ≤
      100000000000 * ((encodeChoraTerm c₁).length + (encodeChoraTerm z₁).length +
        (encodeChoraTerm c₂).length + (encodeChoraTerm z₂).length +
        (encodeChoraTerm G).length) +
        10000000 * (codeTag + treeTag) + 1000000000000 := by
  have hs1 := stdNatF_len_le c₁
  have hb1 := baseF_len_le z₁
  have hl1 := envLookupF_len_le G c₁ z₁
  have hs2 := stdNatF_len_le c₂
  have hb2 := baseF_len_le z₂
  have hl2 := envLookupF_len_le G c₂ z₂
  have hc := mkAstBinConseqF_len_le codeTag treeTag c₁ c₂ z₁ z₂ G
  simp only [mkAstCBodyF, impF_len, andF_len]
  omega

theorem mkAstCInnerF_len_le (codeTag treeTag : ℕ)
    (c₁ z₁ G : ChoraTerm) :
    (mkAstCInnerF codeTag treeTag c₁ z₁ G).len ≤
      1000000000000 * ((encodeChoraTerm c₁).length + (encodeChoraTerm z₁).length +
        (encodeChoraTerm G).length) +
        100000000 * (codeTag + treeTag) + 10000000000000 := by
  have hb := mkAstCBodyF_len_le codeTag treeTag
    (liftTerm 2 c₁) (liftTerm 2 z₁) (var 1) (var 0) (liftTerm 2 G)
  have hc := liftTerm_len_le 2 c₁
  have hz := liftTerm_len_le 2 z₁
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstCInnerF, forallF_len]
  omega

theorem mkAstCRuleF_len_le (codeTag treeTag : ℕ) (G : ChoraTerm) :
    (mkAstCRuleF codeTag treeTag G).len ≤
      10000000000000 * (encodeChoraTerm G).length +
        100000000 * (codeTag + treeTag) + 100000000000000 := by
  have hb := mkAstCInnerF_len_le codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
  have hl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [mkAstCRuleF, forallF_len]
  omega

theorem mkAstMinClosedF_len_le (G : ChoraTerm) :
    (mkAstMinClosedF G).len ≤
      1000000000000000 * (encodeChoraTerm G).length + 10000000000000000 := by
  have h1 := mkAstBinVarRuleF_len_le 0 0 G
  have h2 := mkAstBinVarRuleF_len_le 1 1 G
  have h3 := mkAstBinVarRuleF_len_le 5 7 G
  have h4 := mkAstMCRuleF_len_le 4 2 G
  have h5 := mkAstUnaryRuleF_len_le 6 3 G
  have h6 := mkAstUnaryRuleF_len_le 8 5 G
  have h7 := mkAstUnaryRuleF_len_le 9 6 G
  have h8 := mkAstCRuleF_len_le 7 4 G
  simp only [mkAstMinClosedF, andF_len]
  omega

theorem mkAstZFF_len_le (c z : ChoraTerm) :
    (mkAstZFF c z).len ≤
      10000000000000000 * ((encodeChoraTerm c).length + (encodeChoraTerm z).length) +
        100000000000000000 := by
  have hstd := stdNatF_len_le c
  have hbase := baseF_len_le z
  have hclosed := mkAstMinClosedF_len_le (var 0)
  have hlook := envLookupF_len_le (var 0) (liftTerm 1 c) (liftTerm 1 z)
  have hlc := liftTerm_len_le 1 c
  have hlz := liftTerm_len_le 1 z
  have h0 := var_len 0
  simp only [mkAstZFF, andF_len, forallF_len, impF_len]
  omega

theorem mkAstZFF_len_le_budget : (mkAstZFF .x .x).len ≤ 10 ^ 20 := by
  have h := mkAstZFF_len_le .x .x
  rw [encodeChoraTerm_len_x] at h
  change (mkAstZFF .x .x).len ≤ 100000000000000000000
  omega
