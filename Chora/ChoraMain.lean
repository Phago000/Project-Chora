/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.FOUDomination
public import Chora.LNGNRefDomination
public import Chora.ChoraGrowth
public import Chora.ChoraUncomputable
public import Chora.SeventhDayDomination
public import Chora.ConcreteDomination
public import Chora.OrigZFCU1
public import Chora.OrigLNGNDomination

/-!
# Project Chora: flagship summary

This public entry point re-exports all seven flagship theorem families:

1. `universal_fou10_domination` (no large cardinals, arbitrary universe model);
2. `universal_lngn_ref_domination`, `universal_lngn_exactSum_domination`,
   `universal_lngn_code_domination` (arbitrary coherent LNGN model);
3. `choraHier_step_strict_lt`, `choraEngine_googol_strict_chain`,
   `choraEngine_dominates_computable`, `choraEngine_not_computable`;
4. `seventhDay_lt_choraEngine`, `seventhDay_lt_choraHier_zero` (together with
   the `SDMKHier` anti-collapse triple in `Chora.SeventhDayTarget`);
5. `concrete_lngn_inplace_kill`, `I_min_coherent`,
   `I_min_models_reference_theory`, `I_min_extended_replacement`;
6. `concrete_lngn_V_kappa0_kill`, `choraEngine_iso_invariant`;
7. `V_leastTI_FullModel_satisfies_origT`, `origU_satisfies_ZFC_U1`,
   `origExtendedSeparationParam`, `origU_choice_fn`,
   `V_leastTI_FullModel_satisfies_origT_complete`,
   `literal_multivar_henkin_inconsistent`,
   `origHenkinAt_wo_u0_example`, `origDefIn_iff_IMin`,
   `origLNGN_lt_choraEngine_V_leastTI`, `origLNGN_lt_choraEngine_I_min`
   (original Japanese LNGN fidelity bridge under unary `Θ`-free `Henkin₁`
   with unparenthesised `t₁ ∈ t₂` and full-ordinal object-language `U₁`).

The only large-cardinal input is always an explicit local parameter
`h : ∃ κ : Ordinal, TI κ`; no global axiom is introduced.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section
