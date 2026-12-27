# Formalizing warehouse inventory targets

**4/4 principal results proved in Lean, with 123 additional proof roots.** The project formalizes the transition from one inventory order target to a continuum, the resulting finite-list cost loss, and the long-lead-time cutoff asymptotics.

| Paper result | Lean declaration | Mathematical scope |
| --- | --- | --- |
| Proposition 3.1 and equation (3.2) | `OWMR.proposition_3_1` | Optimal receipt and common physical gain; equality on the closed lower side of the threshold, strict separation above it, with base-stock attainment below. |
| Theorem 2.3 | `OWMR.theorem_2_3` | Closed lower-side base-stock regime; under the two strict interior tests, a local upper-side regime with a unique optimal invariant law, continuous minimizing action, a continuum of targets and a strict gap for every fixed finite target list. |
| Theorem 2.4 | `OWMR.theorem_2_4` | With the specified endpoint-inclusive density conditions, an absolutely continuous target component and two-sided order J⁻² bounds on the best finite-list cost loss, for all list sizes J ≥ 2 and valid starts. |
| Supplement Proposition 1 | `OWMR.supplement_proposition_1` | Positive lead-time cutoff, exact shortfall formula and root limit; first-moment and Gamma asymptotic equivalents under their stated local density and power-tail hypotheses. |

The 127 checked proof roots comprise four principal results, 106 supporting propositions, four assembly implications, eleven groups and two aggregate results. See [THEOREMS.tsv](THEOREMS.tsv) for the ordered inventory. The independent semantic audit confirmed the statements' original quantifiers and the main paper/supplement correspondence. Extended-real cost differences are expressed as additive inequalities with the same finite gain.

The audited source built cleanly from a fresh project directory: 1,356 project objects covering 452 modules matched byte for byte. Local standalone Lean checker, NanoDa and the installed con-ron accepted the complete 412,832,117-byte Solution export (SHA-256 `790117287840fc8baa8d64f393ba2f4ccc91491bd3f2eaa112000850aa7bd6b7`). All 127 roots depend only on `propext`, `Quot.sound` and `Classical.choice`. The protected pinned Palomar mechanical verification is run by the [GitHub Actions workflow](https://github.com/h-lu/warehouse-order-targets-continuum/actions/workflows/lean.yml), whose result is separate from the local evidence.

## Reproduce

Install Elan and use the pinned Lean and Mathlib versions.

```sh
cd formalization
sha256sum --check --strict PROOF-SOURCES.sha256
lake exe cache get
lake build Solution Solution.Index
lake env lean CheckAll.lean
lake env lean Audit/Applicability.lean
```

The [Challenge](Challenge.lean) provides the frozen statement types for protected comparison against [Solution](Solution.lean); the regular Solution build does not import it. The original audited source digests, prior to a wording-only Solution comment update and public Lake configuration changes, are in [AUDITED-SOURCE.sha256](AUDITED-SOURCE.sha256). Current sources are listed in [PROOF-SOURCES.sha256](PROOF-SOURCES.sha256). The Comparator configuration is [comparator.json](comparator.json).

Original Lean code: [Apache-2.0](LICENSE); [license and attribution notices](NOTICE.md). The separately published mathematical article and supplement retain CC BY 4.0.
