/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalMainCodesF
public import Chora.OrigFreeInEvalMainRuleSemF

/-!
# Canonical good graph for free-in evaluation
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Semantic validity of a free-in triple. -/
def OrigFreeInValid (kv cv kk : ℕ) : Prop :=
  (kv = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t ∧ kk ∈ freeVarsTerm t) ∨
  (kv = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ kk ∈ freeVarsTermList ts) ∨
  (kv = 2 ∧ ∃ P : OrigFormula, cv = origMetaCode P ∧ kk ∈ freeVars P)

/-- The canonical class containing all valid free-in triples. -/
noncomputable def origFreeInGoodG (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun c : M.Carrier => ∃ kv cv kk : ℕ,
    c = M.natEmbed (code3 kv cv kk) ∧ OrigFreeInValid kv cv kk⟩⟩

theorem origFreeInGoodG_mem_iff (M : UniverseModel.{u}) (kv cv kk : ℕ) :
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) (origFreeInGoodG M) ↔
      OrigFreeInValid kv cv kk := by
  unfold origFreeInGoodG
  simp only [baseObj]
  rw [higherMem_lift]
  constructor
  · rintro ⟨k, c, a, hc, hV⟩
    have hkc : code3 kv cv kk = code3 k c a := M.natEmbed_inj hc
    rcases code3_injective hkc with ⟨rfl, rfl, rfl⟩
    exact hV
  · intro hV
    exact ⟨kv, cv, kk, rfl, hV⟩

theorem origFreeInGoodG_mem_term (M : UniverseModel.{u}) (tv kk : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 0 tv kk))) (origFreeInGoodG M)) :
    ∃ t : OrigTerm, tv = origSyntaxTermCode t ∧ kk ∈ freeVarsTerm t := by
  rcases (origFreeInGoodG_mem_iff M 0 tv kk).1 h with h0 | h1 | h2
  · exact h0.2
  · exact absurd h1.1 (by decide)
  · exact absurd h2.1 (by decide)

theorem origFreeInGoodG_mem_list (M : UniverseModel.{u}) (tv kk : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 1 tv kk))) (origFreeInGoodG M)) :
    ∃ ts : OrigTermList, tv = origSyntaxListCode ts ∧ kk ∈ freeVarsTermList ts := by
  rcases (origFreeInGoodG_mem_iff M 1 tv kk).1 h with h0 | h1 | h2
  · exact absurd h0.1 (by decide)
  · exact h1.2
  · exact absurd h2.1 (by decide)

theorem origFreeInGoodG_mem_form (M : UniverseModel.{u}) (tv kk : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 2 tv kk))) (origFreeInGoodG M)) :
    ∃ P : OrigFormula, tv = origMetaCode P ∧ kk ∈ freeVars P := by
  rcases (origFreeInGoodG_mem_iff M 2 tv kk).1 h with h0 | h1 | h2
  · exact absurd h0.1 (by decide)
  · exact absurd h1.1 (by decide)
  · exact h2.2

theorem origFreeInValid_of_varSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInVarSem M kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, hcv⟩
  refine Or.inl ⟨rfl, .var kk, ?_, by simp [freeVarsTerm]⟩
  simpa [origSyntaxTermCode, toTokensTerm] using hcv

theorem origFreeInValid_of_univSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInUnarySem M OrigSymUnivPred 0 0 kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, su, sl, sr, C, hsuR, hslR, hsrR, hmem, hcv⟩
  obtain ⟨t, hCcode, hfree⟩ := origFreeInGoodG_mem_term M (origEncode C) kk hmem
  have hCeq : C = (toTokensTerm t).map symCode := by
    apply origEncode_injective
    simpa [origSyntaxTermCode] using hCcode
  have hsu : su = symCode .univ := (origSymUnivPred_iff_symCode su).1 hsuR
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  refine Or.inl ⟨rfl, .univ t, ?_, ?_⟩
  · rw [hcv, hsu, hsl, hsr, hCeq]
    simp [origSyntaxTermCode, toTokensTerm, List.append_assoc]
  · simpa [freeVarsTerm] using hfree

theorem origFreeInValid_of_thetaSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInUnarySem M OrigSymThetaPred 0 0 kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, su, sl, sr, C, hsuR, hslR, hsrR, hmem, hcv⟩
  obtain ⟨t, hCcode, hfree⟩ := origFreeInGoodG_mem_term M (origEncode C) kk hmem
  have hCeq : C = (toTokensTerm t).map symCode := by
    apply origEncode_injective
    simpa [origSyntaxTermCode] using hCcode
  have hsu : su = symCode .theta := (origSymThetaPred_iff_symCode su).1 hsuR
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  refine Or.inl ⟨rfl, .theta t, ?_, ?_⟩
  · rw [hcv, hsu, hsl, hsr, hCeq]
    simp [origSyntaxTermCode, toTokensTerm, List.append_assoc]
  · simpa [freeVarsTerm] using hfree

theorem origFreeInValid_of_negSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInUnarySem M OrigSymNegPred 2 2 kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, su, sl, sr, C, hsuR, hslR, hsrR, hmem, hcv⟩
  obtain ⟨P, hCcode, hfree⟩ := origFreeInGoodG_mem_form M (origEncode C) kk hmem
  have hCeq : C = (toTokens P).map symCode := by
    apply origEncode_injective
    simpa [origMetaCode] using hCcode
  have hsu : su = symCode .neg := (origSymNegPred_iff_symCode su).1 hsuR
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  refine Or.inr (Or.inr ⟨rfl, .neg P, ?_, ?_⟩)
  · rw [hcv, hsu, hsl, hsr, hCeq]
    simp [origMetaCode, toTokens, List.append_assoc]
  · simpa [freeVars] using hfree

theorem origFreeInValid_of_funcSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInIdx3Sem M OrigSymFuncPred 0 1 kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, iv, lv, sv, argsCode, ts, hsvR, hargs, hlv, hmem, hcv⟩
  obtain ⟨ts', hargs', hfree⟩ := origFreeInGoodG_mem_list M argsCode kk hmem
  have htsEq : ts' = ts := origFreeInEvalMainListCode_injective (hargs'.symm.trans hargs)
  subst ts'
  have hsv : sv = symCode (.func ts.len iv) := by
    rw [(origSymFuncPred_iff_symCode iv lv sv).1 hsvR, hlv]
  refine Or.inl ⟨rfl, .func iv ts, ?_, ?_⟩
  · rw [hcv, hsv]
    simp [origSyntaxTermCode, toTokensTerm]
  · simpa [freeVarsTerm] using hfree

theorem origFreeInValid_of_relSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInIdx3Sem M OrigSymRelPred 2 1 kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, iv, lv, sv, argsCode, ts, hsvR, hargs, hlv, hmem, hcv⟩
  obtain ⟨ts', hargs', hfree⟩ := origFreeInGoodG_mem_list M argsCode kk hmem
  have htsEq : ts' = ts := origFreeInEvalMainListCode_injective (hargs'.symm.trans hargs)
  subst ts'
  have hsv : sv = symCode (.rel ts.len iv) := by
    rw [(origSymRelPred_iff_symCode iv lv sv).1 hsvR, hlv]
  refine Or.inr (Or.inr ⟨rfl, .rel iv ts, ?_, ?_⟩)
  · rw [hcv, hsv]
    simp [origMetaCode, toTokens, List.append_assoc]
  · simpa [freeVars] using hfree

theorem origFreeInValid_of_consSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInConsSem M kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, hA | hB⟩
  · rcases hA with ⟨sl, sr, tv, tsv, T, ts, hslR, hsrR, hmem, htv, htsv, hcv⟩
    obtain ⟨t, htcode, hfree⟩ := origFreeInGoodG_mem_term M tv kk hmem
    have hTeq : T = (toTokensTerm t).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxTermCode] using htv.symm.trans htcode
    have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
    have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
    refine Or.inr (Or.inl ⟨rfl, .cons t ts, ?_, ?_⟩)
    · rw [hcv, hsl, hsr, hTeq]
      simp [origSyntaxListCode, toTokensTermList, List.append_assoc]
    · simp [freeVarsTermList, hfree]
  · rcases hB with ⟨sl, sr, tv, tsv, t, tsC, hslR, hsrR, hmem, htv, htsv, hcv⟩
    obtain ⟨ts, htscode, hfree⟩ := origFreeInGoodG_mem_list M tsv kk hmem
    have htsCeq : tsC = (toTokensTermList ts).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxListCode] using htsv.symm.trans htscode
    have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
    have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
    refine Or.inr (Or.inl ⟨rfl, .cons t ts, ?_, ?_⟩)
    · rw [hcv, hsl, hsr, htsCeq]
      simp [origSyntaxListCode, toTokensTermList, List.append_assoc]
    · simp [freeVarsTermList, hfree]

theorem origFreeInValid_of_memSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInMemSem M kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, sl, sm, sr, t1v, t2v, B, D, hslR, hsmR, hsrR,
    ht1, ht2, hbranch, hcv⟩
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsm : sm = symCode .mem := (origSymMemPred_iff_symCode sm).1 hsmR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  rcases hbranch with ⟨hmem1, hg2⟩ | ⟨hmem2, hg1⟩
  · obtain ⟨t1, ht1code, hfree1⟩ := origFreeInGoodG_mem_term M t1v kk hmem1
    rcases hg2 with ⟨t2, ht2code⟩
    have hBeq : B = (toTokensTerm t1).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxTermCode] using ht1.symm.trans ht1code
    have hDeq : D = (toTokensTerm t2).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxTermCode] using ht2.symm.trans ht2code
    refine Or.inr (Or.inr ⟨rfl, .mem t1 t2, ?_, ?_⟩)
    · rw [hcv, hsl, hsm, hsr, hBeq, hDeq]
      simp [origMetaCode, toTokens, List.append_assoc]
    · simp [freeVars, hfree1]
  · obtain ⟨t2, ht2code, hfree2⟩ := origFreeInGoodG_mem_term M t2v kk hmem2
    rcases hg1 with ⟨t1, ht1code⟩
    have hBeq : B = (toTokensTerm t1).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxTermCode] using ht1.symm.trans ht1code
    have hDeq : D = (toTokensTerm t2).map symCode := by
      apply origEncode_injective
      simpa [origSyntaxTermCode] using ht2.symm.trans ht2code
    refine Or.inr (Or.inr ⟨rfl, .mem t1 t2, ?_, ?_⟩)
    · rw [hcv, hsl, hsm, hsr, hBeq, hDeq]
      simp [origMetaCode, toTokens, List.append_assoc]
    · simp [freeVars, hfree2]

theorem origFreeInValid_of_impSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInImpSem M kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, sl, sm, sr, t1v, t2v, B, D, hslR, hsmR, hsrR,
    ht1, ht2, hbranch, hcv⟩
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsm : sm = symCode .imp := (origSymImpPred_iff_symCode sm).1 hsmR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  rcases hbranch with ⟨hmem1, hg2⟩ | ⟨hmem2, hg1⟩
  · obtain ⟨P, hPcode, hfreeP⟩ := origFreeInGoodG_mem_form M t1v kk hmem1
    rcases hg2 with ⟨Q, hQcode⟩
    have hBeq : B = (toTokens P).map symCode := by
      apply origEncode_injective
      simpa [origMetaCode] using ht1.symm.trans hPcode
    have hDeq : D = (toTokens Q).map symCode := by
      apply origEncode_injective
      simpa [origMetaCode] using ht2.symm.trans hQcode
    refine Or.inr (Or.inr ⟨rfl, .imp P Q, ?_, ?_⟩)
    · rw [hcv, hsl, hsm, hsr, hBeq, hDeq]
      simp [origMetaCode, toTokens, List.append_assoc]
    · simp [freeVars, hfreeP]
  · obtain ⟨Q, hQcode, hfreeQ⟩ := origFreeInGoodG_mem_form M t2v kk hmem2
    rcases hg1 with ⟨P, hPcode⟩
    have hBeq : B = (toTokens P).map symCode := by
      apply origEncode_injective
      simpa [origMetaCode] using ht1.symm.trans hPcode
    have hDeq : D = (toTokens Q).map symCode := by
      apply origEncode_injective
      simpa [origMetaCode] using ht2.symm.trans hQcode
    refine Or.inr (Or.inr ⟨rfl, .imp P Q, ?_, ?_⟩)
    · rw [hcv, hsl, hsm, hsr, hBeq, hDeq]
      simp [origMetaCode, toTokens, List.append_assoc]
    · simp [freeVars, hfreeQ]

theorem origFreeInValid_of_exSem (M : UniverseModel.{u}) {kv cv kk : ℕ}
    (h : OrigFreeInExSem M kv cv kk (origFreeInGoodG M)) :
    OrigFreeInValid kv cv kk := by
  rcases h with ⟨rfl, sex, sv, sl, sr, iv, D, hsexR, hsvR, hslR, hsrR,
    hmem, hneq, hcv⟩
  obtain ⟨P, hDcode, hfree⟩ := origFreeInGoodG_mem_form M (origEncode D) kk hmem
  have hDeq : D = (toTokens P).map symCode := by
    apply origEncode_injective
    simpa [origMetaCode] using hDcode
  have hsex : sex = symCode .ex := (origSymExPred_iff_symCode sex).1 hsexR
  have hsv : sv = symCode (.var iv) := (origSymVarPred_iff_symCode iv sv).1 hsvR
  have hsl : sl = symCode .lp := (origSymLpPred_iff_symCode sl).1 hslR
  have hsr : sr = symCode .rp := (origSymRpPred_iff_symCode sr).1 hsrR
  refine Or.inr (Or.inr ⟨rfl, .ex iv P, ?_, ?_⟩)
  · rw [hcv, hsex, hsv, hsl, hsr, hDeq]
    simp [origMetaCode, toTokens, List.append_assoc]
  · simpa [freeVars] using (Finset.mem_erase.mpr ⟨hneq, hfree⟩)

theorem origFreeInGoodG_ruleSem (M : UniverseModel.{u}) :
    OrigFreeInRuleSem M (origFreeInGoodG M) where
  var := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_varSem M h)
  univ := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_univSem M h)
  theta := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_thetaSem M h)
  func := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_funcSem M h)
  cons := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_consSem M h)
  mem := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_memSem M h)
  rel := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_relSem M h)
  neg := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_negSem M h)
  imp := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_impSem M h)
  ex := fun _ _ _ h => (origFreeInGoodG_mem_iff M _ _ _).2 (origFreeInValid_of_exSem M h)

theorem origFreeInClosedF_of_ruleSem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInClosedF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (S : OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env)) :
    ChoraEvalWith M trPred (origFreeInClosedF.{u} G) h x env cEnv := by
  unfold origFreeInClosedF at h ⊢
  have hTerm := wf_andF_left h
  have hRest := wf_andF_right h
  have hList := wf_andF_left hRest
  have hForm := wf_andF_right hRest
  rw [andF_eval_canon M trPred _ _ h hTerm hRest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hRest hList hForm x env cEnv]
  rw [origFreeInTermRulesF_eval_nat M trPred G hG hTerm x env cEnv]
  rw [origFreeInListRulesF_eval_nat M trPred G hG hList x env cEnv]
  rw [origFreeInFormRulesF_eval_nat M trPred G hG hForm x env cEnv]
  exact ⟨⟨S.var, S.univ, S.theta, S.func⟩, S.cons,
    ⟨S.mem, S.rel, S.neg, S.imp, S.ex⟩⟩

theorem origFreeInGoodG_closed (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInClosedF.{u} (var 0))
      (origFreeInClosedF_wellScoped (d := d + 1)
        (wellScoped_var (d := d + 1) (by omega)))
      x (choraPushEnv (origFreeInGoodG M) env) cEnv := by
  have hG0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hws : WellScopedChora (d + 1) 0 (origFreeInClosedF.{u} (var 0)) = true :=
    origFreeInClosedF_wellScoped (d := d + 1) hG0
  have S : OrigFreeInRuleSem M (ChoraEvalTerm M (var 0) hG0 x
      (choraPushEnv (origFreeInGoodG M) env)) := by
    rw [choraEvalTerm_var_zero M (origFreeInGoodG M) x env hG0]
    exact origFreeInGoodG_ruleSem M
  exact origFreeInClosedF_of_ruleSem M trPred (var 0) hG0 hws x
    (choraPushEnv (origFreeInGoodG M) env) cEnv S
