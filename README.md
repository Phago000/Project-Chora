# Project Chora

[![Lean Action CI](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25614702.svg)](https://doi.org/10.5281/zenodo.25614702)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A Lean 4.37.0 / Mathlib4 formalization of a model-parametric higher-order reflection engine (`ChoraEngine`) over arbitrary universe models, together with machine-checked domination theorems over First-Order Universe Theory (`FOU10`), `ReferenceLNGN`, `Project-SeventhDay`'s `sdSeventhDayNumber`, all total computable functions, and an original Japanese Large Number Garden Number (`OrigLNGN`) fidelity bridge under the consistent unary `Θ`-free `Henkin₁` schema.

This repository is the third entry in a formalization trilogy following [Project-KETHER](https://github.com/Phago000/Project-KETHER) (`v0.1.0`) and [Project-SeventhDay](https://github.com/Phago000/Project-SeventhDay) (`v0.1.1`).

## Scope & Main Results

All theorems are verified in Lean `v4.37.0` with Mathlib4 `v4.37.0` (`rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a`), with zero `sorry`, zero custom global `axiom`s, and zero authored-source `Classical.choose` / `WellFounded.fix`. Large-cardinal existence is always passed as an explicit local hypothesis `h : ∃ κ : Ordinal.{0}, TI κ` rather than a global axiom.

| Theorem Family | Module | Key Result |
|---|---|---|
| Universal `FOU10` domination | `Chora/FOUDomination.lean` | `universal_fou10_domination`: `FOU10 M < ChoraEngine M (10 ^ 100)` for every `UniverseModel M` (zero large cardinals) |
| Uniform `ReferenceLNGN` domination | `Chora/LNGNRefDomination.lean` | `universal_lngn_ref_domination`, `universal_lngn_exactSum_domination`, `universal_lngn_code_domination` over any `CoherentLNGNModel M` |
| Strict truth-jump growth & uncomputability | `Chora/ChoraGrowth.lean`, `Chora/ChoraUncomputable.lean` | `choraHier_step_strict_lt`, `choraEngine_googol_strict_chain`, `choraEngine_dominates_computable`, `choraEngine_not_computable` |
| `SeventhDay` domination | `Chora/SeventhDayDomination.lean` | `seventhDay_lt_choraEngine`, `seventhDay_lt_choraHier_zero` on `ZFSetModel` (with `SDMKHier` anti-collapse triple in `Chora/SeventhDayTarget.lean`) |
| Concrete `I_min` & `V_{κ₀}` instantiation | `Chora/ConcreteDomination.lean` | `concrete_lngn_inplace_kill`, `concrete_lngn_V_kappa0_kill`, `I_min_models_reference_theory`, `choraEngine_iso_invariant` |
| Original Japanese LNGN fidelity bridge (`Henkin₁`) | `Chora/OrigLNGNSemantics.lean`, `Chora/OrigLNGNDomination.lean` | `V_leastTI_FullModel_satisfies_origT`, `literal_multivar_henkin_inconsistent`, `origHenkinAt_wo_u0_example`, `origDefIn_iff_IMin`, `origLNGN_lt_choraEngine_V_leastTI`, `origLNGN_lt_choraEngine_I_min` |

## Honest Scope & Mathematical Boundaries

To keep the formal claims precise and avoid overclaiming:

1. **Axiom & Choice Transparency**: Authored source files contain `0` occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `Classical.choose`, `HEq`, `WellFounded.fix`, `Acc.rec`, and `cast`. Kernel `#print axioms` footprints lie strictly within standard Lean/Mathlib `{propext, Classical.choice, Quot.sound}`. Specifically, `Classical.choice` enters both transitively via Mathlib (`WellOrderingRel.isWellOrder.wf`, `Classical.propDecidable`) and directly in the non-TCB proof-helper accessor `OrigDomModel.data` (`Chora/OrigDomModel.lean`).
2. **Literal Multi-Variable Henkin vs. Unary `Henkin₁`**: In `Chora/OrigEval.lean` we prove `literal_multivar_henkin_inconsistent` (the literal multi-variable Henkin schema is inconsistent in any model with at least two elements). Our original-LNGN formalization `OrigLNGN h` implements the consistent per-level unary `Θ`-free `Henkin₁` schema (`origHenkinAt`, induced by the ambient `zfChoice`) with explicit `∅` defaults for invalid/closed/multi-variable/`Θ` codes, trivial interpretation (`∅`/`False`) for additional non-logical `const`/`func`/`rel` symbols, and unrestricted `0`-ary `func`/`rel` (which makes `OrigCandidates` a superset, strengthening domination). `V_leastTI_FullModel_satisfies_origT` explicitly packages five inner-level properties (`OrigExtendedReplacementParam`, layerwise `Henkin₁`, `U₂`, `U₃` Grothendieck closure, and `WO(U(0))` in `U(1)`); outer `ZF_L` and general-level `AC` hold mathematically in `V_{leastTI}` without being separately bundled in that conjunction.
3. **Model-Parametric Domination**: Domination theorems compare functions pointwise on the **same** model `M` (for instance `V_leastTI_FullModel h` and `(I_min h).toUniverseModel`), not a single fixed constant dominating stronger external models. `universal_lngn_code_domination` is a uniform upper bound over `CoherentLNGNModel`s.
4. **Informal Proof-Theoretic Ceiling (Not Formalized Inside Lean)**: Over a base model `M` of rank `λ` with cardinality `ℶ_λ`, `HigherObj M` has cardinality `ℶ_{λ + ω²}` and `MetaClass M` has cardinality `ℶ_{λ + ω² + 1}`, placing `ChoraEngine M (10 ^ 100)` informally within `Th₁(V_{λ + ω² + 2}, ∈, U, Θ)`. This upper-bound calibration is a metamathematical note rather than a Lean-formalized theorem.

## Repository Structure & Verification

- `Chora.lean` — root library entry point (`338` `.lean` files total, `~120.4k` LOC).
- `Chora/ChoraMain.lean` — flagship re-export summary.
- `Chora/Audit.lean` & `Chora/AuditS0.lean`–`Chora/AuditS5C2.lean` — kernel `#print axioms` audit suite (`4,152` checks total).
- `SPEC.md` — full technical specification and design documentation.
- `colab/Project_Chora_Independent_Verify.ipynb` — zero-warning standalone Google Colab verification notebook (`341/341` SHA-256 lock + full `lake build` + `4,152` `#print axioms` checks).
- `reports/` — archived per-stage axiom logs, direct-compile timings, and static scan outputs.

### Building Locally

```bash
lake exe cache get
lake build
lake env lean Chora/Audit.lean
```

## License

Released under the [Apache 2.0 License](LICENSE).
