# Project Chora — Technical Specification (`v0.1.0`)

## 1. Overview

**Project Chora** is a Lean `v4.37.0` / Mathlib4 `v4.37.0` (`rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) formalization of a model-parametric higher-order reflection engine (`ChoraEngine`) over arbitrary set-theoretic universe models.

The formalization establishes machine-checked strict domination results over four distinct benchmarks within a single 14-character prefix-encoded higher-order language (`ChoraFormula`):

1. **First-Order Universe Theory (`FOU10`)** over every `UniverseModel M` (no large-cardinal hypotheses);
2. **Reference Large Number Garden Number (`ReferenceLNGN`, exact-sum and code variants)** uniformly over every `CoherentLNGNModel M`;
3. **Proper-class / Morse–Kelley truth-jump hierarchy (`sdSeventhDayNumber`)** on `ZFSetModel`;
4. **Original Japanese Large Number Garden Number (`OrigLNGN`)** under the consistent per-level unary `Θ`-free `Henkin₁` schema on both the full-ordinal model `V_leastTI_FullModel h` and the minimal model `(I_min h).toUniverseModel`, alongside strict truth-jump growth and total-computable-function domination (`choraEngine_dominates_computable`, `choraEngine_not_computable`).

All large-cardinal assumptions are passed as explicit local hypotheses `h : ∃ κ : Ordinal.{0}, TI κ` rather than global axioms.

---

## 2. Core Type-Theoretic & Semantic Architecture

### 2.1 Universe Models (`Chora/UniverseModel.lean`)
A `UniverseModel.{u}` packages a carrier `Carrier : Type u`, membership `mem : Carrier → Carrier → Prop`, two unary operations `univFn` and `thetaFn`, and an injective embedding `natEmbed : ℕ → Carrier` satisfying standard arithmetic and set-theoretic closure properties.

### 2.2 Cumulative Higher-Order Tower (`Chora/HigherOrder.lean`)
Over any `M : UniverseModel.{u}`, Lean 4's impredicative `Prop` constructs a zero-universe-bump higher-order tower:
- **Finite-order layers (`Order1`)**: iterated powersets `M.Carrier → Prop` over `ℕ`;
- **Transfinite `ω²`-indexed cumulative objects (`HigherObj M.Carrier : Type u`)**: packaged via a dependent `Sigma` type without universe elevation, reaching cardinality `ℶ_{λ + ω²}` over a base model `M` of rank `λ` with `|M| = ℶ_λ`;
- **Meta-classes (`MetaClass M.Carrier := HigherObj M.Carrier → Prop`)**: reaching cardinality `ℶ_{λ + ω² + 1}`, with membership and existential quantification falling back into `Prop`.

### 2.3 Prefix-Free Object Language & Truth-Jump Engine (`Chora/ChoraSyntax.lean`, `Chora/ChoraEval.lean`, `Chora/ChoraEngine.lean`)
- **Syntax**: 14-character prefix-free alphabet (`choraAlphabetSet_card = 14`, `choraEncode_prefix_inj`, `choraEncode_injective`), unary de Bruijn indices, and `WellScopedChora d cd` scope guards.
- **Stratified Truth Jump (`ChoraHier`)**: Level `0` forbids the truth predicate `.tr` (`noTr = true`); level `m + 1` queries level-`m` truth only on closed formulas encoded via Kuratowski ASTs, eliminating self-referential paradoxes.
- **Anti-Collapse Guarantees**: Every naming hierarchy (`ChoraHier`, `ChoraDiag`, `ChoraEngine`, `SDMKHier`) is backed by finiteness of candidate sets, strict lower bounds (`lt_*_of_name`), tight upper bounds (`*_le_iff`), and attained maxima.
- **Engine**: `ChoraDiag M n := ChoraHier M n n` and `ChoraEngine M n := (ChoraDiag M)^[7] n`.

---

## 3. Object-Language Arithmetic, Satisfaction & Domination Theorems

### 3.1 Bootstrap & `FOU10` Domination
- Using symmetric unordered-pair graphs in `Order1 M 2`, `ChoraFormula` bootstraps standard naturals, addition, multiplication, `Nat.pair`, Knuth up-arrow `hyper10`, and `10 ^ 100` (`googolFormula`) with explicit compositional length bounds.
- `universal_fou10_domination` (`Chora/FOUDomination.lean`) proves `FOU10 M < ChoraEngine M (10 ^ 100)` for every `UniverseModel M` without large cardinals.

### 3.2 `CoherentLNGNModel` & Uniform `ReferenceLNGN` Domination
- `CoherentLNGNModel M` (`Chora/CoherentLNGN.lean`) characterizes compatibility between a model's CNF embedding and local truncations of `univFn`/`thetaFn`.
- Using Block-2 five-slot records (`Block2Record.rec5F`), Kuratowski environments (`KuratowskiEnv`), and exact finite-set summation (`FiniteSumDef.finiteSumF`), `Chora/LNGNRefDomination.lean` proves:
  - `universal_lngn_ref_domination`
  - `universal_lngn_exactSum_domination`
  - `universal_lngn_code_domination` (uniform upper bound over coherent models).

### 3.3 Self-Reflection, Growth & Uncomputability
- `Chora/ChoraGrowth.lean` proves `choraHier_step_strict_lt` (for `10 ^ 10 ≤ n`) and `choraEngine_googol_strict_chain`.
- `Chora/ChoraUncomputable.lean` embeds partial recursive functions (`Partrec`) inside `ChoraFormula` and proves `choraEngine_dominates_computable` and `choraEngine_not_computable`.

### 3.4 `SeventhDay` Domination
- `Chora/SeventhDayTarget.lean` mirrors the Morse–Kelley truth-jump hierarchy `SDMKHier` and `sdSeventhDayNumber` on `ZFSetModel` (`Carrier := ZFSet.{0}`), including `sdMkEncode_prefix_injective` and the full `SDMKHier` anti-collapse triple (`finite_sdMkCandidates`, `lt_sdMkHier_of_name`, `sdMkHier_le_iff`, `pred_sdMkHier_eq_zero_or_mem`).
- `Chora/SeventhDayDomination.lean` uses an even/odd joint object-class environment (`MKJointEnv`) and proves `seventhDay_lt_choraHier_zero` and `seventhDay_lt_choraEngine`.

### 3.5 Concrete Models Under `TI` (`I_min` & `V_{κ₀}`)
- Given a local hypothesis `h : ∃ κ : Ordinal.{0}, TI κ`, `Chora/InaccTower.lean` and `Chora/GrothendieckUniverse.lean` construct an inaccessible tower and global well-ordering choice `zfChoice` (via `WellFounded.min (WellOrderingRel.isWellOrder.wf)`).
- `Chora/MinimalLNGNModel.lean` and `Chora/ConcreteDomination.lean` build the minimal coherent model `I_min h` (`V_{κ_{ε₀}}`) and `V_{κ₀}`, proving `I_min_coherent`, `I_min_models_reference_theory`, `I_min_extended_replacement`, `concrete_lngn_inplace_kill`, `concrete_lngn_V_kappa0_kill`, and `choraEngine_iso_invariant`.

### 3.6 Original Japanese LNGN Fidelity Bridge (`Henkin₁`)
- **Inconsistency of Literal Multi-Variable Henkin**: `Chora/OrigEval.lean` proves `literal_multivar_henkin_inconsistent`, showing that the literal multi-variable Henkin axiom schema is inconsistent in any domain with at least two elements.
- **Consistent Per-Level Unary `Θ`-Free `Henkin₁`**: `Chora/OrigHenkin.lean` defines `origHenkinAt` per inaccessible level `origU h α` for unary `Θ`-free formulas (`freeVars P ⊆ {i}`, explicit `∅` default for invalid/closed/multi-variable/`Θ` codes). `Chora/OrigHenkinWitnesses.lean` verifies three concrete witnesses:
  - `origHenkinAt_omega_example` (selecting `ω` via a unary formula),
  - `origHenkinAt_level_dependent_example` (level-dependent witness selection),
  - `origHenkinAt_wo_u0_example` (embedding a strict well-ordering of `U(0)` inside `U(1)`).
- **Full-Ordinal Model & Verbatim Syntax**: `Chora/FullVLeastTIModel.lean`, `Chora/OrigCNFSyntax.lean`, `Chora/OrigSymbolCode.lean`, `Chora/OrigMetaCode.lean`, and `Chora/OrigLNGNSemantics.lean` establish the untruncated full-ordinal model conjunction `V_leastTI_FullModel_satisfies_origT` (explicitly bundling five inner-level properties: `OrigExtendedReplacementParam`, layerwise `Henkin₁`, `U₂`, `U₃` Grothendieck closure, and `WO(U(0))` in `U(1)`), prime-recursive `origCnf` (including `origCnf 17 = ω`), 13-kind `OrigSymbol`, `origEncode` (first data prime `3`), parenthesized `toTokens`, `origMetaCode_injective`, full-assignment universal-closure `OrigDefIn` (with trivial `∅`/`False` interpretation of additional non-logical `const`/`func`/`rel` symbols and unrestricted `0`-ary `func`/`rel`), exact-sum `OrigLNGN`, and independent `I_min` local-semantics equivalence (`origDefIn_iff_IMin`).
- **Dual-Model Zero-Backdoor Domination**: `Chora/OrigDomModel.lean`, `Chora/OrigLNGNFormula.lean`, and `Chora/OrigLNGNDomination.lean` construct a single closed `noTr` formula `origLngnFormula` (`origLngnFormula_len_le : origLngnFormula.len ≤ 10 ^ 100`) using two nested class quantifiers (`S_-` at `cd = 1` and `S_+` at `cd = 2`) and total functional environments, proving:
  - `origLNGN_lt_choraHier_zero_V_leastTI` and `origLNGN_lt_choraEngine_V_leastTI`
  - `origLNGN_lt_choraHier_zero_I_min` and `origLNGN_lt_choraEngine_I_min`.

---

## 4. Trusted Computing Base & Mathematical Boundaries

1. **Kernel Axiom Footprint**: Every declaration audited in `Chora/Audit.lean` and `Chora/AuditS0.lean`–`Chora/AuditS5C2.lean` depends strictly on standard Lean 4 / Mathlib axioms `⊆ {propext, Classical.choice, Quot.sound}`. Authored source files contain `0` occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `Classical.choose`, `HEq`, `WellFounded.fix`, `Acc.rec`, and `cast`. `Classical.choice` enters both transitively via Mathlib (`WellOrderingRel.isWellOrder.wf` used with `WellFounded.min`, and `Classical.propDecidable`) and directly in the non-TCB proof-helper accessor `OrigDomModel.data` (`Chora/OrigDomModel.lean`).
2. **Model-Parametric Scope & Canonical Interpretation**: All domination inequalities hold pointwise on the shared model `M` (`V_leastTI_FullModel h`, `(I_min h).toUniverseModel`, `ZFSetModel`, or arbitrary `UniverseModel`/`CoherentLNGNModel`), not as a single fixed constant dominating stronger external models. `OrigLNGN h` is evaluated on the canonical structure with trivial `∅`/`False` interpretations of additional non-logical symbols and `zfChoice`-induced layerwise `Henkin₁`.
3. **Informal Proof-Theoretic Ceiling (Not Formalized Inside Lean)**: Over a base model `M` of rank `λ` with cardinality `ℶ_λ`, `HigherObj M` has cardinality `ℶ_{λ + ω²}` and `MetaClass M` has cardinality `ℶ_{λ + ω² + 1}`, placing `ChoraEngine M (10 ^ 100)` informally within `Th₁(V_{λ + ω² + 2}, ∈, U, Θ)`. This upper-bound calibration is a metamathematical note rather than a Lean-formalized theorem.
