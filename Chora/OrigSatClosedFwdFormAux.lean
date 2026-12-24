/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormBodyEval
public import Chora.OrigSatClosedBridgeForm
public import Chora.OrigSatClosedFwdAux
/-!
# Forward code-shape lemmas for the formula clauses

The syntax codes of the original formulas satisfy the shape predicates used by
the right-hand sides of the Tarski clauses.  These are the forward counterparts
of `formSyntaxChildCode_*`, `formBinCode_*`, `formNegCode_eq`, `formExCode_eq`
and `formRelCode_eq` from `OrigSatClosedBridgeForm`.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem formSyntaxChildCode_term_of {useTheta : Bool} {t : OrigTerm}
    (hpre : useTheta = false → hasThetaTerm t = false) :
    FormSyntaxChildCode useTheta 0 (origTermCode t) := by
  unfold FormSyntaxChildCode
  left
  exact ⟨rfl, t, hpre, rfl⟩

theorem formSyntaxChildCode_form_of {useTheta : Bool} {P : OrigFormula}
    (hpre : useTheta = false → hasTheta P = false) :
    FormSyntaxChildCode useTheta 2 (origMetaCode P) := by
  unfold FormSyntaxChildCode
  right
  right
  exact ⟨rfl, P, hpre, rfl⟩

theorem formBinCode_mem_of (t₁ t₂ : OrigTerm) :
    FormBinCode OrigSymLpPred OrigSymMemPred OrigSymRpPred
      (origTermCode t₁) (origTermCode t₂) (origMetaCode (.mem t₁ t₂)) := by
  refine ⟨symCode .lp, symCode .mem, symCode .rp,
    (origSymLpPred_iff_symCode _).2 rfl, (origSymMemPred_iff_symCode _).2 rfl,
    (origSymRpPred_iff_symCode _).2 rfl,
    (toTokensTerm t₁).map symCode, (toTokensTerm t₂).map symCode, rfl, rfl, ?_⟩
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formNegCode_of (P : OrigFormula) :
    FormNegCode OrigSymNegPred OrigSymLpPred OrigSymRpPred
      (origMetaCode P) (origMetaCode (.neg P)) := by
  refine ⟨symCode .neg, symCode .lp, symCode .rp,
    (origSymNegPred_iff_symCode _).2 rfl, (origSymLpPred_iff_symCode _).2 rfl,
    (origSymRpPred_iff_symCode _).2 rfl, (toTokens P).map symCode, rfl, ?_⟩
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formBinCode_imp_of (P Q : OrigFormula) :
    FormBinCode OrigSymLpPred OrigSymImpPred OrigSymRpPred
      (origMetaCode P) (origMetaCode Q) (origMetaCode (.imp P Q)) := by
  refine ⟨symCode .lp, symCode .imp, symCode .rp,
    (origSymLpPred_iff_symCode _).2 rfl, (origSymImpPred_iff_symCode _).2 rfl,
    (origSymRpPred_iff_symCode _).2 rfl,
    (toTokens P).map symCode, (toTokens Q).map symCode, rfl, rfl, ?_⟩
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formExCode_of (i : ℕ) (P : OrigFormula) :
    FormExCode OrigSymExPred OrigSymLpPred OrigSymRpPred OrigSymVarPred
      i (origMetaCode P) (origMetaCode (.ex i P)) := by
  refine ⟨symCode .ex, symCode (.var i), symCode .lp, symCode .rp,
    (origSymExPred_iff_symCode _).2 rfl,
    (origSymLpPred_iff_symCode _).2 rfl, (origSymRpPred_iff_symCode _).2 rfl,
    (origSymVarPred_iff_symCode i _).2 rfl,
    (toTokens P).map symCode, rfl, ?_⟩
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formRelCode_of (useTheta : Bool) (rn : ℕ) (args : OrigTermList)
    (hpre : useTheta = false → hasThetaTermList args = false) :
    FormRelCode OrigSymRelPred useTheta (origSyntaxListCode args)
      (origMetaCode (.rel rn args)) := by
  refine ⟨rn, args.len, args,
    symCode (.rel args.len rn), (toTokensTermList args).map symCode, hpre, rfl, rfl,
    (origSymRelPred_iff_symCode rn args.len _).2 rfl, ?_, ?_⟩
  · exact rfl
  · simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

/-! ## Evaluation of the guarded clause extensions from their code shapes -/ 

theorem formBotExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormBotExtraGF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hF : F = baseObj M (M.natEmbed fv)) (hsym : FormSymCode OrigSymBotPred fv) :
    ChoraEvalWith M trPred
      (origSatFormBotExtraGF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  unfold origSatFormBotExtraGF at hGF ⊢
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  refine ⟨?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h1 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormBotExtraF_eval M trPred A B C D E F fv hF h2 x cEnv).2 hsym

theorem formMemExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (dv ev fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormMemExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hD : D = baseObj M (M.natEmbed dv)) (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (hd : FormSyntaxChildCode useTheta 0 dv) (he : FormSyntaxChildCode useTheta 0 ev)
    (hb : FormBinCode OrigSymLpPred OrigSymMemPred OrigSymRpPred dv ev fv) :
    ChoraEvalWith M trPred
      (origSatFormMemExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatFormMemExtraGF at hGF ⊢
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  have h3 := wf_andF_left h2
  have h4 := wf_andF_right h2
  have h5 := wf_andF_left h4
  have h6 := wf_andF_right h4
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h2 h3 h4 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h4 h5 h6 x _ cEnv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 2) h1 v2 x _ cEnv).2
      ⟨dv, by rw [termVar2 M A B C D E F x v2, hD]⟩
  · exact (origStdNatF_eval_cd M trPred (var 1) h3 v1 x _ cEnv).2
      ⟨ev, by rw [termVar1 M A B C D E F x v1, hE]⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h5 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormMemExtraF_eval M trPred useTheta A B C D E F dv ev fv
      hD hE hF h6 x cEnv).2 ⟨hd, he, hb⟩

theorem formRelExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (dv fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormRelExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hD : D = baseObj M (M.natEmbed dv)) (hF : F = baseObj M (M.natEmbed fv))
    (hb : FormRelCode OrigSymRelPred useTheta dv fv) :
    ChoraEvalWith M trPred
      (origSatFormRelExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatFormRelExtraGF at hGF ⊢
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  have h3 := wf_andF_left h2
  have h4 := wf_andF_right h2
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h2 h3 h4 x _ cEnv]
  refine ⟨?_, ?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 2) h1 v2 x _ cEnv).2
      ⟨dv, by rw [termVar2 M A B C D E F x v2, hD]⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormRelExtraF_eval M trPred useTheta A B C D E F dv fv hD hF h4 x cEnv).2 hb

theorem formNegExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (dv fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormNegExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hD : D = baseObj M (M.natEmbed dv)) (hF : F = baseObj M (M.natEmbed fv))
    (hd : FormSyntaxChildCode useTheta 2 dv)
    (hb : FormNegCode OrigSymNegPred OrigSymLpPred OrigSymRpPred dv fv) :
    ChoraEvalWith M trPred
      (origSatFormNegExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatFormNegExtraGF at hGF ⊢
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  have h3 := wf_andF_left h2
  have h4 := wf_andF_right h2
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h2 h3 h4 x _ cEnv]
  refine ⟨?_, ?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 2) h1 v2 x _ cEnv).2
      ⟨dv, by rw [termVar2 M A B C D E F x v2, hD]⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormNegExtraF_eval M trPred useTheta A B C D E F dv fv hD hF h4 x cEnv).2
      ⟨hd, hb⟩

theorem formImpExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (dv ev fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormImpExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hD : D = baseObj M (M.natEmbed dv)) (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (hd : FormSyntaxChildCode useTheta 2 dv) (he : FormSyntaxChildCode useTheta 2 ev)
    (hb : FormBinCode OrigSymLpPred OrigSymImpPred OrigSymRpPred dv ev fv) :
    ChoraEvalWith M trPred
      (origSatFormImpExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatFormImpExtraGF at hGF ⊢
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  have h3 := wf_andF_left h2
  have h4 := wf_andF_right h2
  have h5 := wf_andF_left h4
  have h6 := wf_andF_right h4
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h2 h3 h4 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h4 h5 h6 x _ cEnv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 2) h1 v2 x _ cEnv).2
      ⟨dv, by rw [termVar2 M A B C D E F x v2, hD]⟩
  · exact (origStdNatF_eval_cd M trPred (var 1) h3 v1 x _ cEnv).2
      ⟨ev, by rw [termVar1 M A B C D E F x v1, hE]⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h5 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormImpExtraF_eval M trPred useTheta A B C D E F dv ev fv
      hD hE hF h6 x cEnv).2 ⟨hd, he, hb⟩

theorem formExExtraGF_eval_of {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (dv ev fv : ℕ)
    (hGF : WellScopedChora 6 cd
      (origSatFormExExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hD : D = baseObj M (M.natEmbed dv)) (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (he : FormSyntaxChildCode useTheta 2 ev)
    (hb : FormExCode OrigSymExPred OrigSymLpPred OrigSymRpPred OrigSymVarPred dv ev fv) :
    ChoraEvalWith M trPred
      (origSatFormExExtraGF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hGF x
      (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  unfold origSatFormExExtraGF at hGF ⊢
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have h1 := wf_andF_left hGF
  have h2 := wf_andF_right hGF
  have h3 := wf_andF_left h2
  have h4 := wf_andF_right h2
  rw [andF_eval_canon M trPred _ _ hGF h1 h2 x _ cEnv]
  rw [andF_eval_canon M trPred _ _ h2 h3 h4 x _ cEnv]
  refine ⟨?_, ?_, ?_⟩
  · exact (origStdNatF_eval_cd M trPred (var 1) h1 v1 x _ cEnv).2
      ⟨ev, by rw [termVar1 M A B C D E F x v1, hE]⟩
  · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x _ cEnv).2
      ⟨fv, by rw [termVar0 M A B C D E F x v0, hF]⟩
  · exact (origSatFormExExtraF_eval M trPred useTheta A B C D E F dv ev fv
      hD hE hF h4 x cEnv).2 ⟨he, hb⟩
theorem formSymCode_bot_of : FormSymCode OrigSymBotPred (origMetaCode .bot) := by
  refine ⟨symCode .bot, (origSymBotPred_iff_symCode _).2 rfl, ?_⟩
  simp [origMetaCode, toTokens]
