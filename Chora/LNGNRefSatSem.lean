/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatSemDefs

/-!
# Relative Tarski satisfaction: closedness and uniqueness

This module proves that the canonical truth metaclass satisfies all nine
relative Tarski clauses and that every closed metaclass agrees with relative
LNGN evaluation on guarded, well-scoped syntax.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem term_x_of_code {t : LNGNTerm}
    (h : lngnAstTerm t = 1 + Nat.pair 0 0) : t = .x := by
  cases t with
  | x => rfl
  | b i =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 1 i.toNat = Nat.pair 0 0 := by omega
      have h10 := (Nat.pair_eq_pair.mp hp).1
      omega
  | u s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 0 0 := by omega
      have h20 := (Nat.pair_eq_pair.mp hp).1
      omega
  | theta s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 0 0 := by omega
      have h30 := (Nat.pair_eq_pair.mp hp).1
      omega

private theorem term_b_of_code {t : LNGNTerm} {k : ℕ}
    (h : lngnAstTerm t = 1 + Nat.pair 1 k) :
    t = .b (lngnIdxOfNat k) := by
  cases t with
  | x =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 0 0 = Nat.pair 1 k := by omega
      have h01 := (Nat.pair_eq_pair.mp hp).1
      omega
  | b i =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 1 i.toNat = Nat.pair 1 k := by omega
      have hik : i.toNat = k := (Nat.pair_eq_pair.mp hp).2
      have hi : i = lngnIdxOfNat k :=
        lngnIdx_toNat_injective (by simpa [lngnIdxOfNat_toNat] using hik)
      rw [hi]
  | u s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 1 k := by omega
      have h21 := (Nat.pair_eq_pair.mp hp).1
      omega
  | theta s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 1 k := by omega
      have h31 := (Nat.pair_eq_pair.mp hp).1
      omega

private theorem term_u_of_code {t : LNGNTerm} {sub : ℕ}
    (h : lngnAstTerm t = 1 + Nat.pair 2 sub) :
    ∃ s : LNGNTerm, t = .u s ∧ lngnAstTerm s = sub := by
  cases t with
  | x =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 0 0 = Nat.pair 2 sub := by omega
      have h02 := (Nat.pair_eq_pair.mp hp).1
      omega
  | b i =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 1 i.toNat = Nat.pair 2 sub := by omega
      have h12 := (Nat.pair_eq_pair.mp hp).1
      omega
  | u s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 2 sub := by omega
      exact ⟨s, rfl, (Nat.pair_eq_pair.mp hp).2⟩
  | theta s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 2 sub := by omega
      have h32 := (Nat.pair_eq_pair.mp hp).1
      omega

private theorem term_theta_of_code {t : LNGNTerm} {sub : ℕ}
    (h : lngnAstTerm t = 1 + Nat.pair 3 sub) :
    ∃ s : LNGNTerm, t = .theta s ∧ lngnAstTerm s = sub := by
  cases t with
  | x =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 0 0 = Nat.pair 3 sub := by omega
      have h03 := (Nat.pair_eq_pair.mp hp).1
      omega
  | b i =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 1 i.toNat = Nat.pair 3 sub := by omega
      have h13 := (Nat.pair_eq_pair.mp hp).1
      omega
  | u s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 3 sub := by omega
      have h23 := (Nat.pair_eq_pair.mp hp).1
      omega
  | theta s =>
      simp only [lngnAstTerm] at h
      have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 3 sub := by omega
      exact ⟨s, rfl, (Nat.pair_eq_pair.mp hp).2⟩

private theorem refTruth_termX (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hg : refGuard M iv d a E) :
    RefTermTruth M iv (lngnAstTerm .x) a val E ↔ val = a := by
  constructor
  · rintro ⟨d', t, hws, env, hmatch, hcode, ha, hmem, hval⟩
    have ht : t = .x := (lngnAstTerm_injective hcode).symm
    subst ht
    simpa [LNGNEvalInTerm] using hval
  · intro hval
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    refine ⟨d, .x, rfl, env, hmatch, rfl, haU, hmem, ?_⟩
    simpa [LNGNEvalInTerm] using hval

private theorem refTruth_termB (M : LNGNAdmissibleModel.{u})
    (iv d k : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hg : refGuard M iv d a E) :
    RefTermTruth M iv (1 + Nat.pair 1 k) a val E ↔
      EnvLookupSem M.toUniverseModel E k val := by
  have hcodeB : lngnAstTerm (.b (lngnIdxOfNat k)) = 1 + Nat.pair 1 k := by
    simp [lngnAstTerm, lngnIdxOfNat_toNat]
  constructor
  · rintro ⟨d', t, hws, env, hmatch, hcode, ha, hmem, hval⟩
    have ht : t = .b (lngnIdxOfNat k) := term_b_of_code hcode.symm
    subst ht
    have hlt : k < d' := by
      have := of_decide_eq_true hws
      simpa [WellScopedTerm, lngnIdxOfNat_toNat] using this
    have hv : val = env ⟨k, hlt⟩ := by
      simpa [LNGNEvalInTerm, lngnIdxOfNat_toNat] using hval
    exact (hmatch k val).2 ⟨hlt, hv⟩
  · intro hlook
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    rcases (hmatch k val).1 hlook with ⟨hlt, hv⟩
    have hws : WellScopedTerm d (.b (lngnIdxOfNat k)) = true := by
      simp [WellScopedTerm, lngnIdxOfNat_toNat, hlt]
    refine ⟨d, .b (lngnIdxOfNat k), hws, env, hmatch, hcodeB.symm, haU, hmem, ?_⟩
    simp [LNGNEvalInTerm, lngnIdxOfNat_toNat, hv]

private theorem refTruth_termU (M : LNGNAdmissibleModel.{u})
    (iv d sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hg : refGuard M iv d a E) :
    RefTermTruth M iv (1 + Nat.pair 2 sub) a val E ↔
      ∃ v : M.Carrier, M.mem v (refU M iv) ∧
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv sub a v E ∧
          val = M.univFnAt (cnfOfNat iv) v := by
  constructor
  · rcases hg with ⟨hE, hL, hIn, haU⟩
    rintro ⟨d', t, hws, env, hmatch, hcode, ha, hmem, hval⟩
    rcases term_u_of_code hcode.symm with ⟨s, rfl, hs⟩
    have hwsS : WellScopedTerm d' s = true := hws
    let v := LNGNEvalInTerm M (cnfOfNat iv) s hwsS a env
    have hvU : M.mem v (refU M iv) :=
      lngnEvalInTerm_mem_univCarrier M (cnfOfNat iv) s hwsS a env ha hmem
    have hsubSem : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv sub a v E :=
      (refTermSatSem_refSatMetaClass_iff M iv sub a v E hE hL).2
        ⟨d', s, hwsS, env, hmatch, hs.symm, ha, hmem, rfl⟩
    refine ⟨v, hvU, hsubSem, ?_⟩
    simpa [LNGNEvalInTerm, v] using hval
  · rintro ⟨v, hvU, hsub, hval⟩
    rcases hg with ⟨hE, hL, hIn, haU⟩
    have hsubT : RefTermTruth M iv sub a v E :=
      (refTermSatSem_refSatMetaClass_iff M iv sub a v E hE hL).1 hsub
    rcases hsubT with ⟨d', s, hwsS, env, hmatch, hcodeSub, ha, hmem, hv⟩
    have hwsU : WellScopedTerm d' (.u s) = true := hwsS
    have hcodeU : 1 + Nat.pair 2 sub = lngnAstTerm (.u s) := by
      simp only [lngnAstTerm]
      rw [hcodeSub]
    refine ⟨d', .u s, hwsU, env, hmatch, hcodeU, ha, hmem, ?_⟩
    rw [hval, hv]
    rfl

private theorem refTruth_termTheta (M : LNGNAdmissibleModel.{u})
    (iv d sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hg : refGuard M iv d a E) :
    RefTermTruth M iv (1 + Nat.pair 3 sub) a val E ↔
      ∃ v : M.Carrier, M.mem v (refU M iv) ∧
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv sub a v E ∧
          val = M.thetaFnAt (cnfOfNat iv) v := by
  constructor
  · rcases hg with ⟨hE, hL, hIn, haU⟩
    rintro ⟨d', t, hws, env, hmatch, hcode, ha, hmem, hval⟩
    rcases term_theta_of_code hcode.symm with ⟨s, rfl, hs⟩
    have hwsS : WellScopedTerm d' s = true := hws
    let v := LNGNEvalInTerm M (cnfOfNat iv) s hwsS a env
    have hvU : M.mem v (refU M iv) :=
      lngnEvalInTerm_mem_univCarrier M (cnfOfNat iv) s hwsS a env ha hmem
    have hsubSem : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv sub a v E :=
      (refTermSatSem_refSatMetaClass_iff M iv sub a v E hE hL).2
        ⟨d', s, hwsS, env, hmatch, hs.symm, ha, hmem, rfl⟩
    refine ⟨v, hvU, hsubSem, ?_⟩
    simpa [LNGNEvalInTerm, v] using hval
  · rintro ⟨v, hvU, hsub, hval⟩
    rcases hg with ⟨hE, hL, hIn, haU⟩
    have hsubT : RefTermTruth M iv sub a v E :=
      (refTermSatSem_refSatMetaClass_iff M iv sub a v E hE hL).1 hsub
    rcases hsubT with ⟨d', s, hwsS, env, hmatch, hcodeSub, ha, hmem, hv⟩
    have hwsH : WellScopedTerm d' (.theta s) = true := hwsS
    have hcodeH : 1 + Nat.pair 3 sub = lngnAstTerm (.theta s) := by
      simp only [lngnAstTerm]
      rw [hcodeSub]
    refine ⟨d', .theta s, hwsH, env, hmatch, hcodeH, ha, hmem, ?_⟩
    rw [hval, hv]
    rfl

private theorem refTermTruth_normalize (M : LNGNAdmissibleModel.{u})
    {iv tc : ℕ} {a val : M.Carrier} {E : HigherObj M.Carrier}
    (h : RefTermTruth M iv tc a val E) {d : ℕ} {env : Fin d → M.Carrier}
    (henv : EnvMatchesExact M.toUniverseModel E env) :
    ∃ (t : LNGNTerm) (hws : WellScopedTerm d t = true),
      tc = lngnAstTerm t ∧ M.mem a (refU M iv) ∧
      (∀ j : Fin d, M.mem (env j) (refU M iv)) ∧
      val = LNGNEvalInTerm M (cnfOfNat iv) t hws a env := by
  rcases h with ⟨d', t, hws, env', hmatch, hcode, ha, hmem, hval⟩
  have hd : d' = d := envMatchesExact_unique_depth M.toUniverseModel hmatch henv
  subst d'
  have he : env' = env := envMatchesExact_unique_env M.toUniverseModel hmatch henv
  subst env'
  exact ⟨t, hws, hcode, ha, hmem, hval⟩

private theorem refFormTruth_normalize (M : LNGNAdmissibleModel.{u})
    {iv fc : ℕ} {a : M.Carrier} {E : HigherObj M.Carrier}
    (h : RefFormTruth M iv fc a E) {d : ℕ} {env : Fin d → M.Carrier}
    (henv : EnvMatchesExact M.toUniverseModel E env) :
    ∃ (φ : LNGNFormula) (hws : WellScoped d φ = true),
      fc = lngnAst φ ∧ M.mem a (refU M iv) ∧
      (∀ j : Fin d, M.mem (env j) (refU M iv)) ∧
      LNGNEvalIn M (cnfOfNat iv) φ hws a env := by
  rcases h with ⟨d', φ, hws, env', hmatch, hcode, ha, hmem, heval⟩
  have hd : d' = d := envMatchesExact_unique_depth M.toUniverseModel hmatch henv
  subst d'
  have he : env' = env := envMatchesExact_unique_env M.toUniverseModel hmatch henv
  subst env'
  exact ⟨φ, hws, hcode, ha, hmem, heval⟩

private theorem refTruth_formE (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (t₁ t₂ : LNGNTerm) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hws₁ : WellScopedTerm d t₁ = true) (hws₂ : WellScopedTerm d t₂ = true)
    (hg : refGuard M iv d a E) :
    RefFormTruth M iv (lngnAst (.e t₁ t₂)) a E ↔
      ∃ v₁ v₂ : M.Carrier,
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
            (lngnAstTerm t₁) a v₁ E ∧
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
            (lngnAstTerm t₂) a v₂ E ∧ v₁ = v₂ := by
  rcases hg with ⟨hE, hL, hIn, haU⟩
  constructor
  · rintro ⟨d', φ, hwsφ, env, hmatch, hcode, ha, hmem, heval⟩
    have hφ : φ = .e t₁ t₂ := (lngnAst_injective hcode).symm
    subst hφ
    have hh := (Bool.and_eq_true _ _).mp hwsφ
    let v₁ := LNGNEvalInTerm M (cnfOfNat iv) t₁ hh.1 a env
    let v₂ := LNGNEvalInTerm M (cnfOfNat iv) t₂ hh.2 a env
    have hT₁ : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
        (lngnAstTerm t₁) a v₁ E :=
      (refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₁) a v₁ E hE hL).2
        ⟨d', t₁, hh.1, env, hmatch, rfl, ha, hmem, rfl⟩
    have hT₂ : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
        (lngnAstTerm t₂) a v₂ E :=
      (refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₂) a v₂ E hE hL).2
        ⟨d', t₂, hh.2, env, hmatch, rfl, ha, hmem, rfl⟩
    refine ⟨v₁, v₂, hT₁, hT₂, ?_⟩
    simpa [LNGNEvalIn, v₁, v₂] using heval
  · rintro ⟨v₁, v₂, hT₁, hT₂, hv⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    have htr₁ := refTermTruth_normalize M
      ((refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₁) a v₁ E hE hL).1 hT₁)
      hmatch
    have htr₂ := refTermTruth_normalize M
      ((refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₂) a v₂ E hE hL).1 hT₂)
      hmatch
    rcases htr₁ with ⟨s₁, hws₁', hcode₁, ha₁, hmem₁, hv₁⟩
    rcases htr₂ with ⟨s₂, hws₂', hcode₂, ha₂, hmem₂, hv₂⟩
    have hs₁ : s₁ = t₁ := (lngnAstTerm_injective hcode₁).symm
    have hs₂ : s₂ = t₂ := (lngnAstTerm_injective hcode₂).symm
    subst s₁
    subst s₂
    have hwsE : WellScoped d (.e t₁ t₂) = true := by
      simp [WellScoped, hws₁, hws₂]
    refine ⟨d, .e t₁ t₂, hwsE, env, hmatch, rfl, ?_, ?_, ?_⟩
    · simpa using haU
    · exact hmem
    · change LNGNEvalInTerm M (cnfOfNat iv) t₁ hws₁ a env =
        LNGNEvalInTerm M (cnfOfNat iv) t₂ hws₂ a env
      rw [← hv₁, ← hv₂, hv]

private theorem refTruth_formM (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (t₁ t₂ : LNGNTerm) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hws₁ : WellScopedTerm d t₁ = true) (hws₂ : WellScopedTerm d t₂ = true)
    (hg : refGuard M iv d a E) :
    RefFormTruth M iv (lngnAst (.m t₁ t₂)) a E ↔
      ∃ v₁ v₂ : M.Carrier,
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
            (lngnAstTerm t₁) a v₁ E ∧
        RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
            (lngnAstTerm t₂) a v₂ E ∧ M.mem v₁ v₂ := by
  rcases hg with ⟨hE, hL, hIn, haU⟩
  constructor
  · rintro ⟨d', φ, hwsφ, env, hmatch, hcode, ha, hmem, heval⟩
    have hφ : φ = .m t₁ t₂ := (lngnAst_injective hcode).symm
    subst hφ
    have hh := (Bool.and_eq_true _ _).mp hwsφ
    let v₁ := LNGNEvalInTerm M (cnfOfNat iv) t₁ hh.1 a env
    let v₂ := LNGNEvalInTerm M (cnfOfNat iv) t₂ hh.2 a env
    have hT₁ : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
        (lngnAstTerm t₁) a v₁ E :=
      (refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₁) a v₁ E hE hL).2
        ⟨d', t₁, hh.1, env, hmatch, rfl, ha, hmem, rfl⟩
    have hT₂ : RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv
        (lngnAstTerm t₂) a v₂ E :=
      (refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₂) a v₂ E hE hL).2
        ⟨d', t₂, hh.2, env, hmatch, rfl, ha, hmem, rfl⟩
    refine ⟨v₁, v₂, hT₁, hT₂, ?_⟩
    simpa [LNGNEvalIn, v₁, v₂] using heval
  · rintro ⟨v₁, v₂, hT₁, hT₂, hv⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    have htr₁ := refTermTruth_normalize M
      ((refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₁) a v₁ E hE hL).1 hT₁)
      hmatch
    have htr₂ := refTermTruth_normalize M
      ((refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm t₂) a v₂ E hE hL).1 hT₂)
      hmatch
    rcases htr₁ with ⟨s₁, hws₁', hcode₁, ha₁, hmem₁, hv₁⟩
    rcases htr₂ with ⟨s₂, hws₂', hcode₂, ha₂, hmem₂, hv₂⟩
    have hs₁ : s₁ = t₁ := (lngnAstTerm_injective hcode₁).symm
    have hs₂ : s₂ = t₂ := (lngnAstTerm_injective hcode₂).symm
    subst s₁
    subst s₂
    have hwsM : WellScoped d (.m t₁ t₂) = true := by
      simp [WellScoped, hws₁, hws₂]
    refine ⟨d, .m t₁ t₂, hwsM, env, hmatch, rfl, ?_, ?_, ?_⟩
    · simpa using haU
    · exact hmem
    · change M.mem (LNGNEvalInTerm M (cnfOfNat iv) t₁ hws₁ a env)
        (LNGNEvalInTerm M (cnfOfNat iv) t₂ hws₂ a env)
      rw [← hv₁, ← hv₂]
      exact hv

private theorem refTruth_formN (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hws : WellScoped d φ = true) (hg : refGuard M iv d a E) :
    RefFormTruth M iv (lngnAst (.n φ)) a E ↔
      ¬ RefFormTruth M iv (lngnAst φ) a E := by
  rcases hg with ⟨hE, hL, hIn, haU⟩
  constructor
  · rintro ⟨d', φ', hws', env, hmatch, hcode, ha, hmem, heval⟩
    have hφ : φ' = .n φ := (lngnAst_injective hcode).symm
    subst hφ
    intro hinner
    rcases refFormTruth_normalize M hinner hmatch with
      ⟨ψ, hwsψ, hcodeψ, haψ, hmemψ, hevalψ⟩
    have hψ : ψ = φ := (lngnAst_injective hcodeψ).symm
    subst hψ
    exact heval hevalψ
  · intro hnot
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    have hwsN : WellScoped d (.n φ) = true := hws
    refine ⟨d, .n φ, hwsN, env, hmatch, rfl, haU, hmem, ?_⟩
    intro hφEval
    exact hnot ⟨d, φ, hws, env, hmatch, rfl, haU, hmem, hφEval⟩

private theorem refTruth_formC (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (φ ψ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hwsφ : WellScoped d φ = true) (hwsψ : WellScoped d ψ = true)
    (hg : refGuard M iv d a E) :
    RefFormTruth M iv (lngnAst (.c φ ψ)) a E ↔
      RefFormTruth M iv (lngnAst φ) a E ∧
        RefFormTruth M iv (lngnAst ψ) a E := by
  rcases hg with ⟨hE, hL, hIn, haU⟩
  constructor
  · rintro ⟨d', φ', hws', env, hmatch, hcode, ha, hmem, heval⟩
    have hφ : φ' = .c φ ψ := (lngnAst_injective hcode).symm
    subst hφ
    have hh := (Bool.and_eq_true _ _).mp hws'
    exact ⟨⟨d', φ, hh.1, env, hmatch, rfl, ha, hmem, heval.1⟩,
      ⟨d', ψ, hh.2, env, hmatch, rfl, ha, hmem, heval.2⟩⟩
  · rintro ⟨hφ, hψ⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    rcases refFormTruth_normalize M hφ hmatch with
      ⟨φ', hwsφ', hcodeφ', haφ, hmemφ, hevalφ⟩
    rcases refFormTruth_normalize M hψ hmatch with
      ⟨ψ', hwsψ', hcodeψ', haψ, hmemψ, hevalψ⟩
    have hφ' : φ' = φ := (lngnAst_injective hcodeφ').symm
    have hψ' : ψ' = ψ := (lngnAst_injective hcodeψ').symm
    subst φ'
    subst ψ'
    have hwsC : WellScoped d (.c φ ψ) = true := by
      simp [WellScoped, hwsφ, hwsψ]
    refine ⟨d, .c φ ψ, hwsC, env, hmatch, rfl, haU, hmem, ?_⟩
    exact ⟨hevalφ, hevalψ⟩

private theorem refTruth_formQ (M : LNGNAdmissibleModel.{u})
    (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier)
    (_hws : WellScoped (d + 1) φ = true) (hg : refGuard M iv d a E) :
    RefFormTruth M iv (lngnAst (.q φ)) a E ↔
      ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
        M.mem y (refU M iv) ∧ E'.1 = 1 ∧
          IsLayer12Like M.toUniverseModel E' ∧
          EnvPushSem M.toUniverseModel E y E' ∧
          RefFormSatSem M.toUniverseModel (refSatMetaClass M) iv (lngnAst φ) a E' := by
  rcases hg with ⟨hE, hL, hIn, haU⟩
  constructor
  · rintro ⟨d', φ', hws', env, hmatch, hcode, ha, hmem, heval⟩
    have hφ : φ' = .q φ := (lngnAst_injective hcode).symm
    subst hφ
    have hwsφ : WellScoped (d' + 1) φ = true := hws'
    have hEx : ∃ y : M.Carrier, M.mem y (univCarrier M (cnfOfNat iv)) ∧
        LNGNEvalIn M (cnfOfNat iv) φ hwsφ a (pushEnv y env) := by
      simpa [LNGNEvalIn] using heval
    rcases hEx with ⟨y, hyU, hyEval⟩
    let E' : HigherObj M.Carrier := envObj M.toUniverseModel (pushEnv y env)
    have hE'1 : E'.1 = 1 := rfl
    have hL' : IsLayer12Like M.toUniverseModel E' :=
      isLayer12Like_envObj M.toUniverseModel (pushEnv y env)
    have hmatch' : EnvMatchesExact M.toUniverseModel E' (pushEnv y env) :=
      envMatchesExact_envObj M.toUniverseModel (pushEnv y env)
    have hmem' : ∀ j : Fin (d' + 1), M.mem (pushEnv y env j) (refU M iv) := by
      intro j
      refine Fin.cases ?_ ?_ j
      · simpa [pushEnv] using hyU
      · intro j
        simpa [pushEnv] using hmem j
    have htruth : RefFormTruth M iv (lngnAst φ) a E' :=
      ⟨d' + 1, φ, hwsφ, pushEnv y env, hmatch', rfl, ha, hmem', hyEval⟩
    have hsem : RefFormSatSem M.toUniverseModel (refSatMetaClass M)
        iv (lngnAst φ) a E' :=
      (refFormSatSem_refSatMetaClass_iff M iv (lngnAst φ) a E' hE'1 hL').2 htruth
    refine ⟨y, E', hyU, hE'1, hL', ?_, hsem⟩
    exact envPushSem_envObj_of_matches M.toUniverseModel hmatch y
  · rintro ⟨y, E', hyU, hE'1, hL', hpush, hsub⟩
    rcases (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).1 hIn with
      ⟨_, _, env, hmatch, hmem⟩
    have hsubT : RefFormTruth M iv (lngnAst φ) a E' :=
      (refFormSatSem_refSatMetaClass_iff M iv (lngnAst φ) a E' hE'1 hL').1 hsub
    have hmatchPush : EnvMatchesExact M.toUniverseModel E' (Fin.cases y env) :=
      envMatchesExact_push_of_sem M.toUniverseModel hmatch hpush
    rcases refFormTruth_normalize M hsubT hmatchPush with
      ⟨ψ, hwsψ, hcodeψ, haψ, hmemψ, hevalψ⟩
    have hψ : ψ = φ := (lngnAst_injective hcodeψ).symm
    subst ψ
    have hwsQ : WellScoped d (.q φ) = true := hwsψ
    refine ⟨d, .q φ, hwsQ, env, hmatch, rfl, haU, hmem, ?_⟩
    refine ⟨y, ?_, ?_⟩
    · simpa using hyU
    · change LNGNEvalIn M (cnfOfNat iv) φ hwsψ a (fun i => Fin.cases y env i)
      exact hevalψ

/-- The canonical truth metaclass satisfies all nine relative Tarski clauses. -/
theorem refSatClosed_refSatMetaClass (M : LNGNAdmissibleModel.{u}) :
    RefSatClosed M (refSatMetaClass M) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro iv d a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refTermSatSem_refSatMetaClass_iff M iv (lngnAstTerm .x) a val E hE hL]
    exact refTruth_termX M iv d a val E ⟨hE, hL, hIn, haU⟩
  · intro iv d k a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refTermSatSem_refSatMetaClass_iff M iv (1 + Nat.pair 1 k) a val E hE hL]
    exact refTruth_termB M iv d k a val E ⟨hE, hL, hIn, haU⟩
  · intro iv d sub a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refTermSatSem_refSatMetaClass_iff M iv (1 + Nat.pair 2 sub) a val E hE hL]
    exact refTruth_termU M iv d sub a val E ⟨hE, hL, hIn, haU⟩
  · intro iv d sub a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refTermSatSem_refSatMetaClass_iff M iv (1 + Nat.pair 3 sub) a val E hE hL]
    exact refTruth_termTheta M iv d sub a val E ⟨hE, hL, hIn, haU⟩
  · intro iv d t₁ t₂ a E hws₁ hws₂ hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst (.e t₁ t₂)) a E hE hL]
    exact refTruth_formE M iv d t₁ t₂ a E hws₁ hws₂ ⟨hE, hL, hIn, haU⟩
  · intro iv d t₁ t₂ a E hws₁ hws₂ hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst (.m t₁ t₂)) a E hE hL]
    exact refTruth_formM M iv d t₁ t₂ a E hws₁ hws₂ ⟨hE, hL, hIn, haU⟩
  · intro iv d φ a E hws hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst (.n φ)) a E hE hL]
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst φ) a E hE hL]
    exact refTruth_formN M iv d φ a E hws ⟨hE, hL, hIn, haU⟩
  · intro iv d φ ψ a E hwsφ hwsψ hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst (.c φ ψ)) a E hE hL]
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst φ) a E hE hL]
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst ψ) a E hE hL]
    exact refTruth_formC M iv d φ ψ a E hwsφ hwsψ ⟨hE, hL, hIn, haU⟩
  · intro iv d φ a E hws hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    rw [refFormSatSem_refSatMetaClass_iff M iv (lngnAst (.q φ)) a E hE hL]
    exact refTruth_formQ M iv d φ a E hws ⟨hE, hL, hIn, haU⟩

/-- Every metaclass closed under the nine relative Tarski rules agrees with
relative term evaluation on every guarded finite environment. -/
theorem refSat_term_iff (M : LNGNAdmissibleModel.{u}) {S : MetaClass M.Carrier}
    (hclosed : RefSatClosed M S) (iv : ℕ) :
    ∀ {d : ℕ} (t : LNGNTerm) (hws : WellScopedTerm d t = true)
      (a val : M.Carrier) {E : HigherObj M.Carrier} {env : Fin d → M.Carrier},
      E.1 = 1 → IsLayer12Like M.toUniverseModel E →
      EnvMatchesExact M.toUniverseModel E env →
      M.mem a (refU M iv) →
      (∀ j : Fin d, M.mem (env j) (refU M iv)) →
      (RefTermSatSem M.toUniverseModel S iv (lngnAstTerm t) a val E ↔
        val = LNGNEvalInTerm M (cnfOfNat iv) t hws a env) := by
  rcases hclosed with ⟨⟨hX, hB, hU, hH⟩, _hforms⟩
  intro d t
  induction t generalizing d with
  | x =>
      intro hws a val E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      simpa [LNGNEvalInTerm] using hX iv d a val E hg
  | b i =>
      intro hws a val E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      have hlt : i.toNat < d := of_decide_eq_true hws
      dsimp only [lngnAstTerm]
      rw [hB iv d i.toNat a val E hg]
      simp only [LNGNEvalInTerm]
      constructor
      · intro hlook
        rcases (hmatch i.toNat val).1 hlook with ⟨hlt', hv⟩
        rw [hv]
      · intro hv
        exact (hmatch i.toNat val).2 ⟨hlt, hv⟩
  | u t ih =>
      intro hws a val E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      dsimp only [lngnAstTerm]
      rw [hU iv d (lngnAstTerm t) a val E hg]
      constructor
      · rintro ⟨v, hvU, hvS, hval⟩
        have hvEq : v = LNGNEvalInTerm M (cnfOfNat iv) t hws a env :=
          (ih hws a v (E := E) (env := env) hE hL hmatch ha hmem).1 hvS
        subst v
        simpa [LNGNEvalInTerm] using hval
      · intro hval
        refine ⟨LNGNEvalInTerm M (cnfOfNat iv) t hws a env, ?_, ?_, ?_⟩
        · exact lngnEvalInTerm_mem_univCarrier M (cnfOfNat iv) t hws a env ha hmem
        · exact (ih hws a _ (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · simpa [LNGNEvalInTerm] using hval
  | theta t ih =>
      intro hws a val E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      dsimp only [lngnAstTerm]
      rw [hH iv d (lngnAstTerm t) a val E hg]
      constructor
      · rintro ⟨v, hvU, hvS, hval⟩
        have hvEq : v = LNGNEvalInTerm M (cnfOfNat iv) t hws a env :=
          (ih hws a v (E := E) (env := env) hE hL hmatch ha hmem).1 hvS
        subst v
        simpa [LNGNEvalInTerm] using hval
      · intro hval
        refine ⟨LNGNEvalInTerm M (cnfOfNat iv) t hws a env, ?_, ?_, ?_⟩
        · exact lngnEvalInTerm_mem_univCarrier M (cnfOfNat iv) t hws a env ha hmem
        · exact (ih hws a _ (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · simpa [LNGNEvalInTerm] using hval

/-- Every metaclass closed under the nine relative Tarski rules agrees with
relative formula evaluation on every guarded finite environment. -/
theorem refSat_form_iff (M : LNGNAdmissibleModel.{u}) {S : MetaClass M.Carrier}
    (hclosed : RefSatClosed M S) (iv : ℕ) :
    ∀ {d : ℕ} (φ : LNGNFormula) (hws : WellScoped d φ = true)
      (a : M.Carrier) {E : HigherObj M.Carrier} {env : Fin d → M.Carrier},
      E.1 = 1 → IsLayer12Like M.toUniverseModel E →
      EnvMatchesExact M.toUniverseModel E env →
      M.mem a (refU M iv) →
      (∀ j : Fin d, M.mem (env j) (refU M iv)) →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst φ) a E ↔
        LNGNEvalIn M (cnfOfNat iv) φ hws a env) := by
  have hclosed' := hclosed
  rcases hclosed with ⟨_, hforms⟩
  rcases hforms with ⟨hEcl, hMcl, hNcl, hCcl, hQcl⟩
  intro d φ
  induction φ generalizing d with
  | e t₁ t₂ =>
      intro hws a E env hE hL hmatch ha hmem
      have hh := (Bool.and_eq_true _ _).mp hws
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      rw [hEcl iv d t₁ t₂ a E hh.1 hh.2 hg]
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
        have e₁ := (refSat_term_iff M hclosed' iv t₁ hh.1 a v₁
          (E := E) (env := env) hE hL hmatch ha hmem).1 h₁
        have e₂ := (refSat_term_iff M hclosed' iv t₂ hh.2 a v₂
          (E := E) (env := env) hE hL hmatch ha hmem).1 h₂
        rw [e₁, e₂] at hv
        simpa [LNGNEvalIn] using hv
      · intro heval
        refine ⟨LNGNEvalInTerm M (cnfOfNat iv) t₁ hh.1 a env,
          LNGNEvalInTerm M (cnfOfNat iv) t₂ hh.2 a env, ?_, ?_, ?_⟩
        · exact (refSat_term_iff M hclosed' iv t₁ hh.1 a _
            (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · exact (refSat_term_iff M hclosed' iv t₂ hh.2 a _
            (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · simpa [LNGNEvalIn] using heval
  | m t₁ t₂ =>
      intro hws a E env hE hL hmatch ha hmem
      have hh := (Bool.and_eq_true _ _).mp hws
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      rw [hMcl iv d t₁ t₂ a E hh.1 hh.2 hg]
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
        have e₁ := (refSat_term_iff M hclosed' iv t₁ hh.1 a v₁
          (E := E) (env := env) hE hL hmatch ha hmem).1 h₁
        have e₂ := (refSat_term_iff M hclosed' iv t₂ hh.2 a v₂
          (E := E) (env := env) hE hL hmatch ha hmem).1 h₂
        rw [e₁, e₂] at hv
        simpa [LNGNEvalIn] using hv
      · intro heval
        refine ⟨LNGNEvalInTerm M (cnfOfNat iv) t₁ hh.1 a env,
          LNGNEvalInTerm M (cnfOfNat iv) t₂ hh.2 a env, ?_, ?_, ?_⟩
        · exact (refSat_term_iff M hclosed' iv t₁ hh.1 a _
            (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · exact (refSat_term_iff M hclosed' iv t₂ hh.2 a _
            (E := E) (env := env) hE hL hmatch ha hmem).2 rfl
        · simpa [LNGNEvalIn] using heval
  | n φ ih =>
      intro hws a E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      rw [hNcl iv d φ a E hws hg]
      rw [ih (d := d) hws a (E := E) (env := env) hE hL hmatch ha hmem]
      simp [LNGNEvalIn]
  | c φ ψ ihφ ihψ =>
      intro hws a E env hE hL hmatch ha hmem
      have hh := (Bool.and_eq_true _ _).mp hws
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      rw [hCcl iv d φ ψ a E hh.1 hh.2 hg]
      rw [ihφ (d := d) hh.1 a (E := E) (env := env) hE hL hmatch ha hmem]
      rw [ihψ (d := d) hh.2 a (E := E) (env := env) hE hL hmatch ha hmem]
      simp [LNGNEvalIn]
  | q φ ih =>
      intro hws a E env hE hL hmatch ha hmem
      have hg : refGuard M iv d a E :=
        ⟨hE, hL, (isEnvOfDepthInUSem_iff M.toUniverseModel E d (refU M iv)).2
          ⟨hE, hL, env, hmatch, hmem⟩, ha⟩
      rw [hQcl iv d φ a E hws hg]
      simp only [LNGNEvalIn]
      constructor
      · rintro ⟨y, E', hy, hE'1, hE'L, hpush, hsub⟩
        refine ⟨y, hy, ?_⟩
        have hmatch' : EnvMatchesExact M.toUniverseModel E' (pushEnv y env) :=
          envMatchesExact_push_of_sem M.toUniverseModel hmatch hpush
        have hmem' : ∀ j : Fin (d + 1),
            M.mem (pushEnv y env j) (refU M iv) := by
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa [pushEnv] using hy
          · intro j
            simpa [pushEnv] using hmem j
        have hsubEval := (ih (d := d + 1) hws a
          (E := E') (env := pushEnv y env) hE'1 hE'L hmatch' ha hmem').1 hsub
        exact hsubEval
      · rintro ⟨y, hy, heval⟩
        let E' : HigherObj M.Carrier := envObj M.toUniverseModel (pushEnv y env)
        have hE'1 : E'.1 = 1 := rfl
        have hE'L : IsLayer12Like M.toUniverseModel E' :=
          isLayer12Like_envObj M.toUniverseModel (pushEnv y env)
        have hmatch' : EnvMatchesExact M.toUniverseModel E' (pushEnv y env) :=
          envMatchesExact_envObj M.toUniverseModel (pushEnv y env)
        have hmem' : ∀ j : Fin (d + 1),
            M.mem (pushEnv y env j) (refU M iv) := by
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa [pushEnv] using hy
          · intro j
            simpa [pushEnv] using hmem j
        have hsub : RefFormSatSem M.toUniverseModel S iv (lngnAst φ) a E' :=
          (ih (d := d + 1) hws a (E := E') (env := pushEnv y env)
            hE'1 hE'L hmatch' ha hmem').2 heval
        exact ⟨y, E', hy, hE'1, hE'L,
          envPushSem_envObj_of_matches M.toUniverseModel hmatch y, hsub⟩

end
