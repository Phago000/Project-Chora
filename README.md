# Project Chora

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![Lean Action CI](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25614702.svg)](https://doi.org/10.5281/zenodo.25614702)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-Chora/blob/main/colab/Project_Chora_Independent_Verify.ipynb)

A Lean 4.37.0 / Mathlib4 formalization of a model-parametric higher-order reflection engine (`ChoraEngine`) over arbitrary universe models, with machine-checked domination theorems over First-Order Universe Theory (`FOU10`), `ReferenceLNGN`, `Project-SeventhDay`'s `sdSeventhDayNumber`, all total computable functions, and an original Japanese Large Number Garden Number (`OrigLNGN`) fidelity bridge under the consistent per-level unary `Θ`-free `Henkin₁` schema.

Every module in the repository compiles with zero `sorry`, zero `native_decide`, zero custom global `axiom` declarations, and zero build warnings. Across all 338 Lean files (321 core modules + 17 audit modules, ~120.4k lines of Lean), all 4,152 audited `#print axioms` checks depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The technical specification is in [SPEC.md](SPEC.md).

This repository is the third entry in a formalization trilogy following [Project-KETHER](https://github.com/Phago000/Project-KETHER) (`v0.1.0`, DOI [`10.5281/zenodo.25468085`](https://doi.org/10.5281/zenodo.25468085)) and [Project-SeventhDay](https://github.com/Phago000/Project-SeventhDay) (`v0.1.1`, DOI [`10.5281/zenodo.25510995`](https://doi.org/10.5281/zenodo.25510995)).

## Setting and object language

Rather than fixing a single set model $V_\gamma$ (as in `Project-KETHER`) or hardcoding `ZFSet.{0}` (as in `Project-SeventhDay`), `Project-Chora` is parameterized over an arbitrary `UniverseModel.{u}` (`Chora/UniverseModel.lean`): a carrier `Carrier : Type u`, membership relation `mem`, two unary operations `univFn` and `thetaFn`, and an injective natural-number embedding `natEmbed : ℕ → Carrier`.

Over any `M : UniverseModel.{u}`, Lean 4's impredicative `Prop` yields a cumulative higher-order tower with **zero universe elevation** (`Chora/HigherTower.lean`):
- `HigherObj M.Carrier : Type u` packages a transfinite $\omega^2$-indexed cumulative powerset hierarchy via a dependent `Sigma` type;
- `MetaClass M.Carrier := HigherObj M.Carrier → Prop` forms a full meta-class layer one powerset above `HigherObj`, with existential quantification `∃ S : MetaClass M.Carrier, ...` landing back in `Prop`.

Naming formulas live in a minimal 14-character prefix-free language `ChoraFormula` (`Chora/ChoraSyntax.lean`, `choraAlphabetSet_card = 14`, `choraEncode_prefix_inj`, `choraEncode_injective`) using unary de Bruijn indices and explicit scope guards `WellScopedChora d cd φ = true`, with no built-in arithmetic or pairing primitives. An externally stratified truth-jump predicate `ChoraHier M m n` (`Chora/ChoraEngine.lean`) forbids `.tr` at level $m = 0$ and queries level-$m$ closed Kuratowski AST truth at level $m + 1$. From the provably finite candidate set at each budget $n$, define

$$\mathrm{ChoraDiag}(M, n) := \mathrm{ChoraHier}(M, n, n), \qquad \mathrm{ChoraEngine}(M, n) := (\mathrm{ChoraDiag}(M, \cdot))^{[7]}(n).$$

## Main theorems

**Universal `FOU10` domination (zero large cardinals)**
- `universal_fou10_domination` (`Chora/FOUDomination.lean`): for every `M : UniverseModel.{u}`,

$$\mathrm{FOU10}(M) < \mathrm{ChoraEngine}(M, 10^{100}).$$

**Uniform `ReferenceLNGN` domination over coherent models**
- `universal_lngn_ref_domination`, `universal_lngn_exactSum_domination`, and `universal_lngn_code_domination` (`Chora/LNGNRefDomination.lean`): for every `M : LNGNAdmissibleModel.{u}` satisfying `CoherentLNGNModel M` (`Chora/CoherentLNGN.lean`), `ChoraEngine M.toUniverseModel (10 ^ 100)` strictly dominates the corresponding `ReferenceLNGN` variant (constructed via Block-2 five-slot records `Block2Record.rec5F`, Kuratowski environments, and exact finite-set summation `FiniteSumDef.finiteSumF`).

**Strict truth-jump growth and uncomputability**
- `choraHier_step_strict_lt` (for $10^{10} \le n$) and `choraEngine_googol_strict_chain` (`Chora/ChoraGrowth.lean`): explicit strict growth across truth-jump levels and all 7 diagonal iterations at $10^{100}$.
- `choraEngine_dominates_computable` and `choraEngine_not_computable` (`Chora/ChoraUncomputable.lean`, via partial-recursive embedding in `Chora/PartrecDef.lean`): `ChoraEngine M` eventually strictly dominates every Mathlib `Computable` function $f : \mathbb{N} \to \mathbb{N}$.

**`SeventhDay` domination**
- `seventhDay_lt_choraHier_zero` and `seventhDay_lt_choraEngine` (`Chora/SeventhDayDomination.lean`): on `ZFSetModel` (`Carrier := ZFSet.{0}`),

$$\mathrm{sdSeventhDayNumber} < \mathrm{ChoraHier}(\mathrm{ZFSetModel}, 0, 10^{100}) < \mathrm{ChoraEngine}(\mathrm{ZFSetModel}, 10^{100}),$$

with the mirrored `SDMKHier` syntax and full anti-collapse triple (`finite_sdMkCandidates`, `lt_sdMkHier_of_name`, `sdMkHier_le_iff`, `pred_sdMkHier_eq_zero_or_mem`) verified in `Chora/SeventhDayTarget.lean`.

**Concrete instantiation under Totally Indescribable cardinals (`I_min` and `V_{κ₀}`)**
- Taking `h : ∃ κ : Ordinal.{0}, TI κ` as an explicit local hypothesis, `Chora/MinimalLNGNModel.lean` and `Chora/ConcreteDomination.lean` construct `I_min h` ($V_{\kappa_{\varepsilon_0}}$) and `V_{κ₀}` and prove `I_min_coherent`, `I_min_models_reference_theory`, `I_min_extended_replacement`, `concrete_lngn_inplace_kill`, `concrete_lngn_V_kappa0_kill`, and isomorphism invariance `choraEngine_iso_invariant`.

**Original Japanese LNGN fidelity bridge (`Henkin₁`) and dual-model domination**
- `literal_multivar_henkin_inconsistent` (`Chora/OrigEval.lean`): proves that the literal multi-variable Henkin axiom schema is inconsistent in any domain with at least two distinct elements.
- `origHenkinAt_satisfies_henkin1` (`Chora/OrigHenkin.lean`) and concrete witnesses (`Chora/OrigHenkinWitnesses.lean`): defines per-level unary `Θ`-free `Henkin₁` selection `origHenkinAt` with explicit `∅` defaults, verifying `origHenkinAt_omega_example` (selecting $\omega$), `origHenkinAt_level_dependent_example` (level-dependent selection), and `origHenkinAt_wo_u0_example` (embedding a strict well-ordering of $U(0)$ inside $U(1)$).
- `V_leastTI_FullModel_satisfies_origT` and `origDefIn_iff_IMin` (`Chora/FullVLeastTIModel.lean`, `Chora/OrigCNFSyntax.lean`, `Chora/OrigSymbolCode.lean`, `Chora/OrigMetaCode.lean`, `Chora/OrigLNGNSemantics.lean`): formalizes the untruncated full-ordinal universe tower, prime-recursive `origCnf` (including `origCnf 17 = ω`), 13-kind 4-tuple `OrigSymbol`, `origEncode` (first data prime $3$), parenthesized `toTokens`, `origMetaCode_injective`, full-assignment universal-closure `OrigDefIn`, exact-sum `OrigLNGN`, and independent local-semantics agreement with `I_min h`.
- `origLNGN_lt_choraHier_zero_V_leastTI`, `origLNGN_lt_choraEngine_V_leastTI`, `origLNGN_lt_choraHier_zero_I_min`, and `origLNGN_lt_choraEngine_I_min` (`Chora/OrigDomModel.lean`, `Chora/OrigLNGNFormula.lean`, `Chora/OrigLNGNDomination.lean`): via a single closed `noTr` formula `origLngnFormula` (`origLngnFormula.len ≤ 10 ^ 100`) using two nested class quantifiers (`S_-` at `cd = 1` and `S_+` at `cd = 2`) with zero backdoor oracles,

$$\mathrm{OrigLNGN}(h) < \mathrm{ChoraHier}(M, 0, 10^{100}) < \mathrm{ChoraEngine}(M, 10^{100})$$

holds on both $M = \mathrm{V\_leastTI\_FullModel}\ h$ and $M = (\mathrm{I\_min}\ h).\mathrm{toUniverseModel}$.

## Repository layout

| Place | Contents |
| :--- | :--- |
| `Chora/` | 320 core modules + 17 audit modules (`Audit.lean` and `AuditS0.lean`–`AuditS5C2.lean`) |
| `Chora.lean` | Root import file |
| `Chora/ChoraMain.lean` | Flagship re-export summary across all seven theorem families |
| `SPEC.md` | Technical specification and semantic boundaries |
| `colab/` | Standalone zero-warning Google Colab verification notebook (`Project_Chora_Independent_Verify.ipynb`) |
| `reports/` | Archived per-stage `#print axioms` logs, direct-compile timings, and static scan results |
| `.github/workflows/` | Lean Action CI workflow (`lean_action_ci.yml`) |

## Scope, calibration, and assumptions

- **Explicit large-cardinal hypothesis.** Universal `FOU10`, `ReferenceLNGN`, growth, uncomputability, and `SeventhDay` results use no large-cardinal assumptions. Concrete `I_min`, `V_{κ₀}`, and `OrigLNGN` theorems take `h : ∃ κ : Ordinal.{0}, TI κ` as an explicit local parameter; no global axiom is added.
- **Axioms and choice transparency.** Authored source files contain zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, and `Classical.choose`. All 4,152 audited `#print axioms` checks lie strictly within Lean's standard axioms `{propext, Classical.choice, Quot.sound}`. Specifically, `Classical.choice` enters both transitively via Mathlib (`WellOrderingRel.isWellOrder.wf` used with `WellFounded.min`, and `Classical.propDecidable`) and directly in the non-TCB proof-helper accessor `OrigDomModel.data` (`Chora/OrigDomModel.lean`).
- **Literal multi-variable Henkin vs. unary `Henkin₁`.** Because `literal_multivar_henkin_inconsistent` proves the literal multi-variable Henkin schema inconsistent, `OrigLNGN h` formalizes the consistent per-level unary `Θ`-free `Henkin₁` schema (`origHenkinAt`, induced by the ambient `zfChoice`) with explicit `∅` defaults for invalid/closed/multi-variable/`Θ` codes, trivial (`∅`/`False`) interpretation of additional non-logical `const`/`func`/`rel` symbols, and unrestricted `0`-ary `func`/`rel` (making `OrigCandidates` a superset, which strengthens the domination inequality). `V_leastTI_FullModel_satisfies_origT` explicitly bundles five inner-level conjuncts (`OrigExtendedReplacementParam`, layerwise `Henkin₁`, `U₂`, `U₃` Grothendieck closure, and `WO(U(0))` in `U(1)`); outer `ZF_L` and general-level `AC` hold mathematically in $V_{\mathrm{leastTI}}$ without being separately packaged in that conjunction.
- **Model-parametric domination.** Domination inequalities compare functions pointwise on the **same** model `M` (for example `V_leastTI_FullModel h` or `(I_min h).toUniverseModel`), rather than asserting that a single fixed constant dominates stronger external models. `universal_lngn_code_domination` is a uniform upper bound over `CoherentLNGNModel`s.
- **Informal proof-theoretic ceiling (not formalized inside Lean).** Over a base model `M` of rank $\lambda$ with cardinality $\beth_\lambda$, `HigherObj M` has cardinality $\beth_{\lambda + \omega^2}$ and `MetaClass M` has cardinality $\beth_{\lambda + \omega^2 + 1}$, placing `ChoraEngine M (10 ^ 100)` informally within $\mathrm{Th}_1(V_{\lambda + \omega^2 + 2}, \in, U, \Theta)$. This upper-bound calibration is a metamathematical note rather than a Lean-formalized theorem.

## Building and verification

Requires Lean `v4.37.0` (pinned in `lean-toolchain` and `lake-manifest.json`):

```bash
git clone https://github.com/Phago000/Project-Chora.git
cd Project-Chora
lake exe cache get
lake build
lake env lean Chora/Audit.lean
```

To reproduce the full check on a clean Linux x86_64 VM without installing Lean locally, open [colab/Project_Chora_Independent_Verify.ipynb](colab/Project_Chora_Independent_Verify.ipynb) in Google Colab. The notebook verifies SHA-256 hashes of all 341 audited source and config files, runs the 14-pattern static hygiene scan across all 338 `.lean` files, executes a zero-warning `lake build`, and runs all 4,152 `#print axioms` checks (`AuditS0`–`AuditS5C2` 0-DIFF + 40-check flagship `Audit.lean`).

## License

This project is licensed under the Apache License 2.0. See [LICENSE](LICENSE) for details.
