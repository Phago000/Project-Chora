/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatFormClauses
public import Chora.LNGNRefStepCore
public import Chora.LNGNRefStepCoreEval
public import Chora.ReferenceLNGN

/-!
# The closed relative ten-step formula

`refLngnFormula` asserts that a relative Tarski metamodel exists and that its
tenfold capped reference iteration evaluates to `.x`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The closed formula naming the tenfold relative reference step. -/
def refLngnFormula : ChoraFormula :=
  existsClassF (andF refSatClosedF (refIter10AtSF .x))

theorem refLngnFormula_unaryClosed : UnaryClosed refLngnFormula = true := by
  unfold refLngnFormula UnaryClosed existsClassF
  apply andF_wellScoped
  · exact refSatClosedF_wellScoped
  · exact refIter10AtSF_wellScoped rfl

theorem refLngnFormula_noTr : noTr refLngnFormula = true := by
  simp [refLngnFormula, existsClassF, andF, noTr, refSatClosedF_noTr,
    refIter10AtSF_noTr]

theorem refLngnFormula_len_le : refLngnFormula.len ≤ 10 ^ 100 := by
  have hsat := refSatClosedF_len_le
  have hiter := refIter10AtSF_len_le .x
  have hlen : (encodeChoraTerm ChoraTerm.x).length = 1 := rfl
  have hmain : refLngnFormula.len ≤ 10 ^ 75 := by
    simp only [refLngnFormula, existsClassF_len, andF_len]
    omega
  exact le_trans hmain (by norm_num)

/-- The relative closed formula names exactly the relative benchmark iterate. -/
theorem refLngnFormula_name (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) :
    ChoraName M.toUniverseModel 0 refLngnFormula (ReferenceLNGN M) := by
  have hws : UnaryClosed refLngnFormula = true := refLngnFormula_unaryClosed
  refine ⟨hws, fun a => ?_⟩
  change ChoraEvalWith M.toUniverseModel (fun _ _ => False) refLngnFormula hws a
    Fin.elim0 Fin.elim0 ↔
      a = baseObj M.toUniverseModel (M.natEmbed (ReferenceLNGN M))
  unfold refLngnFormula at hws ⊢
  have hbody : WellScopedChora 0 1
      (andF refSatClosedF (refIter10AtSF .x)) = true := by
    apply andF_wellScoped
    · exact refSatClosedF_wellScoped
    · exact refIter10AtSF_wellScoped rfl
  rw [existsClassF_eval_canon M.toUniverseModel (fun _ _ => False)
    (andF refSatClosedF (refIter10AtSF .x)) hws hbody a Fin.elim0 Fin.elim0]
  have hsat := wf_andF_left hbody
  have hiter := wf_andF_right hbody
  constructor
  · rintro ⟨S, hE⟩
    rw [andF_eval_canon M.toUniverseModel (fun _ _ => False) _ _ hbody hsat hiter
      a Fin.elim0 (choraPushEnv S Fin.elim0)] at hE
    rcases hE with ⟨hSatE, hIterE⟩
    have hclosedS : RefSatClosed M
        (choraPushEnv S Fin.elim0 0) :=
      (refSatClosedF_eval M hM (fun _ _ => False) hsat a
        (choraPushEnv S Fin.elim0)).1 hSatE
    exact (refIter10AtSF_eval_x M hM (fun _ _ => False) hiter a
      (choraPushEnv S Fin.elim0) hclosedS).1 hIterE
  · intro ha
    let S := refSatMetaClass M
    refine ⟨S, ?_⟩
    rw [andF_eval_canon M.toUniverseModel (fun _ _ => False) _ _ hbody hsat hiter
      a Fin.elim0 (choraPushEnv S Fin.elim0)]
    constructor
    · exact (refSatClosedF_eval M hM (fun _ _ => False) hsat a
        (choraPushEnv S Fin.elim0)).2 (refSatClosed_refSatMetaClass M)
    · exact (refIter10AtSF_eval_x M hM (fun _ _ => False) hiter a
        (choraPushEnv S Fin.elim0) (refSatClosed_refSatMetaClass M)).2 ha

end
