# Project Chora

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![Lean Action CI](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Phago000/Project-Chora/actions/workflows/lean_action_ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25614702.svg)](https://doi.org/10.5281/zenodo.25614702)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-Chora/blob/main/colab/Project_Chora_Independent_Verify.ipynb)

A Lean 4.37.0 / Mathlib4 formalization of a model-parametric higher-order reflection engine (`ChoraEngine`) over arbitrary universe models, with machine-checked domination theorems over First-Order Universe Theory (`FOU10`), `ReferenceLNGN`, `Project-SeventhDay`'s `sdSeventhDayNumber`, all total computable functions, and an original Japanese Large Number Garden Number (`OrigLNGN`) fidelity bridge under the consistent per-level unary `Θ`-free `Henkin₁` schema.

**What's new in `v0.1.1` (over frozen Stage 0–5B & `v0.1.0`):**
1. **Verbatim Japanese unparenthesized membership syntax (`t₁ ∈ t₂`)**: aligned `OrigMetaCode.toTokens (.mem t₁ t₂)` (and all Stage 5C-2 object-language syntax, free-variable, and satisfaction closures) with the unparenthesized `c₀ ∈ x₁` notation of the Japanese primary source (L97), while preserving full prefix injectivity (`toTokens_append_inj`, `origMetaCode_injective`) and keeping implication `(.imp P Q)` parenthesized.
2. **Complete full-ordinal object-language `U₁` (`Chora/OrigZFCU1.lean`)**: defined all 8 closed `Θ`-free pure-`∈` `OrigFormula` ZFC sentences (Leibniz-substitution Extensionality, Empty, Pairing, Union, Powerset, Infinity, Foundation, and Zermelo disjoint-family Choice), proved `origU_satisfies_ZFC_U1` at every ordinal `α < leastTI h`, proved full object-language `OrigFormula` Separation (`origExtendedSeparationParam`) and Kuratowski choice functions (`origU_choice_fn`), and packaged `V_leastTI_FullModel_satisfies_origT_complete` (full `U₁` + `U₂` + `U₃` for every `α < leastTI h`, plus the level-1 well-ordering witness `WO(U(0))` in `U(1)`).
3. **Explicit source-fidelity & claim-boundary disclosures**: explicitly documented capture-avoiding `Function.update` + universal closure in `OrigDefIn` (vs. literal L171 `∀ x₁`) and exact base-dependent cardinality `|HigherObj M| = \beth_{\omega^2}(|M|)`.

Every module in the repository compiles with zero `sorry`, zero `native_decide`, zero custom global `axiom` declarations, and zero build warnings. Across all 340 Lean files (`Chora.lean` + 321 library modules + 18 audit modules, 122,270 lines of Lean), all **4,223** audited `#print axioms` checks (`AuditS0`–`AuditS5C2` 4,112/4,112 0-DIFF vs `v0.1.0` + 67 `AuditV011.lean` + 44 flagship `Audit.lean`) depend only on Lean's standard axioms (each declaration's axiom set is `⊆ {propext, Classical.choice, Quot.sound}`, and the union across all 4,223 checks equals `{propext, Classical.choice, Quot.sound}`). The technical specification is in [SPEC.md](SPEC.md).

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
- Taking `h : ∃ κ : Ordinal.{0}, TI κ` as an explicit local hypothesis, `Chora/StandardLNGNModel.lean` and `Chora/ConcreteDomination.lean` construct `I_min h` ($V_{\kappa_{\varepsilon_0}}$) and `V_{κ₀}` and prove `I_min_coherent`, `I_min_models_reference_theory`, `I_min_extended_replacement`, `concrete_lngn_inplace_kill`, `concrete_lngn_V_kappa0_kill`, and isomorphism invariance `choraEngine_iso_invariant`.

**Original Japanese LNGN fidelity bridge (`Henkin₁`), full object-language `U₁`, and dual-model domination**
- `literal_multivar_henkin_inconsistent` (`Chora/OrigEval.lean`): proves that the literal multi-variable Henkin axiom schema is inconsistent in any domain with at least two distinct elements.
- `origHenkinAt_satisfies_henkin1` (`Chora/OrigHenkin.lean`) and concrete witnesses (`Chora/OrigHenkinWitnesses.lean`): defines per-level unary `Θ`-free `Henkin₁` selection `origHenkinAt` with explicit `∅` defaults, verifying `origHenkinAt_omega_example` (selecting $\omega$), `origHenkinAt_level_dependent_example` (level-dependent selection), and `origHenkinAt_wo_u0_example` (embedding a strict well-ordering of $U(0)$ inside $U(1)$).
- `origU_satisfies_ZFC_U1`, `origExtendedSeparationParam`, `origU_choice_fn`, and `V_leastTI_FullModel_satisfies_origT_complete` (`Chora/OrigZFCU1.lean`, `Chora/FullVLeastTIModel.lean`, `Chora/OrigLNGNSemantics.lean`): certifies full-ordinal object-language `U₁` (`∀ α < leastTI h`, all 8 closed `Θ`-free pure-`∈` `OrigFormula` ZFC axioms — Extensionality, Empty, Pairing, Union, Powerset, Infinity, Foundation, Zermelo Choice — plus full `OrigFormula` Separation and Replacement schemas, Kuratowski choice functions, and layerwise unary `Θ`-free `Henkin₁`) together with `U₂`, `U₃`, and `WO(U(0))` in `U(1)`.
- `origCnf`, `OrigSymbol`, `origEncode`, `toTokens`, `origMetaCode_injective`, and `origDefIn_iff_IMin` (`Chora/OrigCNFSyntax.lean`, `Chora/OrigSymbolCode.lean`, `Chora/OrigMetaCode.lean`, `Chora/OrigLNGNSemantics.lean`): formalizes prime-recursive `origCnf` (including `origCnf 17 = ω`), 13-kind 4-tuple `OrigSymbol`, `origEncode` (first data prime $3$), verbatim unparenthesized `t₁ ∈ t₂` (`toTokens`), prefix-injective `origMetaCode_injective`, capture-avoiding universal-closure `OrigDefIn`, exact-sum `OrigLNGN`, and independent local-semantics agreement with `I_min h`.
- `origLNGN_lt_choraHier_zero_V_leastTI`, `origLNGN_lt_choraEngine_V_leastTI`, `origLNGN_lt_choraHier_zero_I_min`, and `origLNGN_lt_choraEngine_I_min` (`Chora/OrigDomModel.lean`, `Chora/OrigLNGNFormula.lean`, `Chora/OrigLNGNDomination.lean`): via a single closed `noTr` formula `origLngnFormula` (`origLngnFormula.len ≤ 10 ^ 100`) using two nested class quantifiers (`S_-` at `cd = 1` and `S_+` at `cd = 2`) with zero backdoor oracles,

$$\mathrm{OrigLNGN}(h) < \mathrm{ChoraHier}(M, 0, 10^{100}) < \mathrm{ChoraEngine}(M, 10^{100})$$

holds on both `M = V_leastTI_FullModel h` and `M = (I_min h).toUniverseModel`.

## Repository layout

| Place | Contents |
| :--- | :--- |
| `Chora/` | 321 core modules + 18 audit modules (`Audit.lean`, `AuditV011.lean`, and `AuditS0.lean`–`AuditS5C2.lean`) |
| `Chora.lean` | Root import file |
| `Chora/ChoraMain.lean` | Flagship re-export summary across all seven theorem families |
| `Chora/OrigZFCU1.lean` | Complete full-ordinal object-language `U₁` (`ZFC ∪ Henkin₁`) certification |
| `SPEC.md` | Technical specification and semantic boundaries |
| `colab/` | Standalone zero-warning Google Colab verification notebook |
| `reports/` | Archived per-stage `#print axioms` logs, direct-compile timings, and static scan results |
| `.github/workflows/` | Lean Action CI workflow (`lean_action_ci.yml`) |

## Scope, calibration, and assumptions

- **Explicit large-cardinal hypothesis.** Universal `FOU10`, `ReferenceLNGN`, growth, uncomputability, and `SeventhDay` results use no large-cardinal assumptions. Concrete `I_min`, `V_{κ₀}`, and `OrigLNGN` theorems take `h : ∃ κ : Ordinal.{0}, TI κ` as an explicit local parameter; no global axiom is added.
- **Axioms and choice transparency.** Authored source files contain zero occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `Classical.choose`, `HEq`, `WellFounded.fix`, `Acc.rec`, and `cast`. All 4,223 audited `#print axioms` checks depend only on Lean's standard axioms: each declaration's axiom set satisfies `⊆ {propext, Classical.choice, Quot.sound}`, and the aggregate union across all 4,223 checks equals `{propext, Classical.choice, Quot.sound}` (no custom axioms or admitted proofs — not choice-free). Specifically, `Classical.choice` enters both transitively via Mathlib (`WellOrderingRel.isWellOrder.wf` used with `WellFounded.min`, and `Classical.propDecidable`) and directly in the non-TCB proof-helper accessor `OrigDomModel.data` (`Chora/OrigDomModel.lean`).
- **Source-faithful reconstruction & explicit conventions.** Because `literal_multivar_henkin_inconsistent` proves the literal multi-variable Henkin schema inconsistent, `OrigLNGN h` is a source-faithful reconstruction with five explicit semantic specifications: (a) consistent per-level unary `Θ`-free `Henkin₁` (`origHenkinAt`, induced by `zfChoice`, explicit `∅` default away from productive unary `Θ`-free codes); (b) verbatim unparenthesized `t₁ ∈ t₂` syntax (`toTokens`, Japanese L97) with parenthesized `(.imp P Q)`; (c) capture-avoiding semantic `Function.update` + universal closure over extra free variables in `OrigDefIn` (whereas literal Japanese L171 `∀ x₁ (P[x₁/x₀] → x₁ = x₀)` captures free `x₁` when `x₁ ∈ FV(P)`); (d) trivial (`∅`/`False`) interpretation of additional non-logical `const`/`func`/`rel` symbols (with `a, i ∈ ℕ`, including `a = 0` matching Japanese L57 `a, i ∈ ω`); and (e) complete inner-level `U₁` (`origU_satisfies_ZFC_U1` + Separation + Replacement + exact-domain Kuratowski choice + unary `Henkin₁`) alongside `U₂` and `U₃` at every `α < leastTI h`, plus the level-1 well-ordering witness `WO(U(0))` inside `U(1)` (`V_leastTI_FullModel_satisfies_origT_complete`).
- **Model-parametric domination.** Domination inequalities compare functions pointwise on the **same** model `M` (for example `V_leastTI_FullModel h` or `(I_min h).toUniverseModel`), rather than asserting that a single fixed constant dominates stronger external models. `universal_lngn_code_domination` is a uniform upper bound over `CoherentLNGNModel`s.
- **Informal proof-theoretic ceiling (not formalized inside Lean).** For an infinite base model `M`, `HigherObj M` has cardinality $\beth_{\omega^2}(|M|)$ and `MetaClass M` has cardinality $\beth_{\omega^2 + 1}(|M|)$ (in particular, over a rank-$\lambda$ model with $|M| = \beth_\lambda$, $\beth_{\lambda + \omega^2}$ and $\beth_{\lambda + \omega^2 + 1}$). Any placement of `ChoraEngine M (10 ^ 100)` within $\mathrm{Th}_1(V_{\lambda + \omega^2 + 2}, \in, U, \Theta)$ is an informal metamathematical calibration, not a Lean-formalized theorem.

## Building and verification

Requires Lean `v4.37.0` (pinned in `lean-toolchain` and `lake-manifest.json`):

```bash
git clone https://github.com/Phago000/Project-Chora.git
cd Project-Chora
lake exe cache get
lake build
lake env lean Chora/Audit.lean
lake env lean Chora/AuditV011.lean
```

## License

This project is licensed under the Apache License 2.0. See [LICENSE](LICENSE) for details.
