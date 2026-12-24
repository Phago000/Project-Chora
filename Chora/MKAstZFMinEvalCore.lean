/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinAux

/-!
# Evaluation of the binary consequence atom
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

theorem sdVarNat_injective : Function.Injective sdVarNat := by
  intro u v h
  cases u with
  | x =>
      cases v with
      | x => rfl
      | b j => simp [sdVarNat] at h
  | b i =>
      cases v with
      | x => simp [sdVarNat] at h
      | b j => exact congrArg SDVar.b (SDIdx.toNat_injective (by simpa [sdVarNat] using h))

/-- Variable semantics at a numerical code is the canonical variable tree. -/
theorem mkVarSem_nat_iff (k : ℕ) (t : HigherObj zfModel.Carrier) :
    MkVarSem (baseObj zfModel (zfModel.natEmbed k)) t ↔
      t = baseObj zfModel (sdVarZF (sdVarOfNat k)) := by
  constructor
  · rintro ⟨k', z, u, hn, hv, huk, hzu⟩
    have hk' : k' = k := by
      apply vnNat_injective
      exact (baseObj_injective zfModel hn).symm
    rw [hk'] at huk
    have hu : u = sdVarOfNat k := by
      apply sdVarNat_injective
      rw [huk, sdVarNat_sdVarOfNat]
    subst hu
    rw [hv, hzu]
  · rintro rfl
    exact ⟨k, sdVarZF (sdVarOfNat k), sdVarOfNat k, rfl, rfl,
      sdVarNat_sdVarOfNat k, rfl⟩

/-- Evaluation of the two-existential binary consequence. -/
theorem mkAstBinConseqF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (ca cb ta tb G : ChoraTerm)
    (hca : WellScopedChoraTerm d ca = true)
    (hcb : WellScopedChoraTerm d cb = true)
    (hta : WellScopedChoraTerm d ta = true)
    (htb : WellScopedChoraTerm d tb = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstBinConseqF codeTag treeTag ca cb ta tb G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstBinConseqF codeTag treeTag ca cb ta tb G) h x env cEnv ↔
      ∃ c z : HigherObj zfModel.Carrier,
        MkNatBinSem codeTag (ChoraEvalTerm zfModel ca hca x env)
          (ChoraEvalTerm zfModel cb hcb x env) c ∧
        MkZFPair2Sem treeTag (ChoraEvalTerm zfModel ta hta x env)
          (ChoraEvalTerm zfModel tb htb x env) z ∧
        MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
  unfold mkAstBinConseqF at h ⊢
  have h1 : WellScopedChora (d + 1) 0
      (existsF
        (andF (mkAstNatBinF codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1))
          (andF (mkAstZFConstPair2F treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0))))) = true :=
    wf_existsF_body h
  rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · rintro ⟨c, Hc⟩
    have h2 : WellScopedChora (d + 2) 0
        (andF (mkAstNatBinF codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1))
          (andF (mkAstZFConstPair2F treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0)))) = true :=
      wf_existsF_body h1
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at Hc
    rcases Hc with ⟨z, Hz⟩
    have hnbws := wf_andF_left h2
    have hrestws := wf_andF_right h2
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := hnbws) (hψ := hrestws)] at Hz
    rcases Hz with ⟨Hnb, Hz⟩
    have hzpws := wf_andF_left hrestws
    have hlws := wf_andF_right hrestws
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hrestws)
      (hφ := hzpws) (hψ := hlws)] at Hz
    rcases Hz with ⟨Hzp, Hlook⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv z (choraPushEnv c env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = c := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = z := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hnb : MkNatBinSem codeTag (ChoraEvalTerm zfModel ca hca x env)
        (ChoraEvalTerm zfModel cb hcb x env) c := by
      have e := (mkAstNatBinF_sem trPred codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1)
        (wellScoped_liftTerm 2 hca) (wellScoped_liftTerm 2 hcb)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) _ x env2 cEnv).1 Hnb
      rw [hvar1, eval_liftTerm_two ca hca x c z env,
        eval_liftTerm_two cb hcb x c z env] at e
      exact e
    have hzp : MkZFPair2Sem treeTag (ChoraEvalTerm zfModel ta hta x env)
        (ChoraEvalTerm zfModel tb htb x env) z := by
      have e := (mkAstZFConstPair2F_sem trPred treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0)
        (wellScoped_liftTerm 2 hta) (wellScoped_liftTerm 2 htb)
        (wellScoped_var (d := d + 2) (by omega)) _ x env2 cEnv).1 Hzp
      rw [hvar0, eval_liftTerm_two ta hta x c z env,
        eval_liftTerm_two tb htb x c z env] at e
      exact e
    have hlookSem : MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
      have e := (envLookupF_eval zfModel trPred (liftTerm 2 G) (var 1) (var 0)
        (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) _ x env2 cEnv).1 Hlook
      dsimp [env2] at hvar1 hvar0 e
      rw [hvar1, hvar0] at e
      rw [eval_liftTerm_two G hG x c z env] at e
      exact e
    exact ⟨c, z, hnb, hzp, hlookSem⟩
  · rintro ⟨c, z, hnb, hzp, hlook⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv z (choraPushEnv c env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = c := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = z := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    dsimp [env2] at hvar1 hvar0
    refine ⟨c, ?_⟩
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := wf_existsF_body h1)]
    refine ⟨z, ?_⟩
    have h2 : WellScopedChora (d + 2) 0
        (andF (mkAstNatBinF codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1))
          (andF (mkAstZFConstPair2F treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0)))) = true :=
      wf_existsF_body h1
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := wf_andF_left h2) (hψ := wf_andF_right h2)]
    constructor
    · refine (mkAstNatBinF_sem trPred codeTag (liftTerm 2 ca) (liftTerm 2 cb) (var 1)
        (wellScoped_liftTerm 2 hca) (wellScoped_liftTerm 2 hcb)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [hvar1, eval_liftTerm_two ca hca x c z env,
        eval_liftTerm_two cb hcb x c z env] using hnb
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := wf_andF_right h2)
      (hφ := wf_andF_left (wf_andF_right h2)) (hψ := wf_andF_right (wf_andF_right h2))]
    constructor
    · refine (mkAstZFConstPair2F_sem trPred treeTag (liftTerm 2 ta) (liftTerm 2 tb) (var 0)
        (wellScoped_liftTerm 2 hta) (wellScoped_liftTerm 2 htb)
        (wellScoped_var (d := d + 2) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [hvar0, eval_liftTerm_two ta hta x c z env,
        eval_liftTerm_two tb htb x c z env] using hzp
    · refine (envLookupF_eval zfModel trPred (liftTerm 2 G) (var 1) (var 0)
        (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [MkLookupSem, hvar1, hvar0,
        eval_liftTerm_two G hG x c z env] using hlook
