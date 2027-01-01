# From one warehouse order target to a continuum

[![Lean formal verification](https://github.com/h-lu/warehouse-order-targets-continuum/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/warehouse-order-targets-continuum/actions/runs/52109655093)

**Formalization scope:** Proposition 3.1, Theorems 2.3–2.4 and Supplement Proposition 1: four selected principal results passed official verification. [official run](https://github.com/h-lu/warehouse-order-targets-continuum/actions/runs/52109655093).

**Haibo Lu · Shanghai Institute of Technology**

[Read the paper (PDF, 39 pages)](reproduction/paper/warehouse-targets.pdf) · [Lead-time supplement (PDF, 4 pages)](reproduction/supplement/lead-time.pdf) · [Download the source and reproducibility package](artifacts/warehouse-order-targets.tar.gz)

## The research problem

In a distribution system, a warehouse can replenish inventory from its supplier and allocate received goods across several retailers. Once goods are dispatched, the destination cannot be changed. This makes the supplier order decision depend not only on aggregate stock but also on how that stock has already been committed.

**When is a single order-up-to level sufficient for optimal inventory control? When does optimal replenishment require a continuum of levels, and what is the economic cost of limiting a controller to finitely many?**

The question goes to the heart of multi-echelon inventory theory: classical base-stock rules work with one fixed target, whereas irreversible allocations can destroy the separability on which simple ordering policies rely. Demonstrating that a particular base-stock rule fails is not enough. An alternative controller can still optimize its allocations, skip orders, and use the entire observed history. A structural result must rule out every such policy restricted to a finite target list, and quantify its loss relative to unrestricted optimal control.

## Background and gap in earlier work

[Clark and Scarf (1960), §4](https://doi.org/10.1287/mnsc.6.4.475) already explain the allocation difficulty introduced by warehouse branches and irreversible commitments. Later work on joint ordering and allocation, warehouse imbalance and relaxed inventory bounds provides important policy-structure and approximation results. For example, [Doğru, de Kok and van Houtum](https://doi.org/10.1007/s10100-012-0246-7) relax the constraint against negative shipments in a related cycle problem.

The present paper asks how many **supplier order targets** are required at a fixed number of retailers, under its own periodic-review and cost assumptions. It distinguishes failure to attain a free-reallocation lower bound from the stronger conclusion that every finite list loses optimality. Its comparison is over all nonanticipating feasible controllers, not a prescribed allocation heuristic.

A related approximation question comes from quantization. The classical inverse-square quantization rate for a given scalar distribution does not itself establish the cost of restricting decisions in a dynamic system, where the policy changes the visited states and can skip orders. Here the paper proves the cost bounds directly using feasible trajectories and common demand histories. See the [paper's introduction](reproduction/paper/warehouse-targets.pdf#page=1) for references and precise comparisons.

## Model and terminology

One warehouse serves a fixed number of retailers, n ≥ 2, with possibly different demand laws, holding and backlog costs, and positive supplier and retail lead times. Demand is independent across retailers and dates; each fixed law is atomless and has full support on a bounded interval starting at zero. Goods are divisible, demand is fully backlogged, and decisions precede current demand. There are no setup charges or transit holding charges.

| Symbol | Meaning |
| --- | --- |
| h | Warehouse holding rate, no greater than any retailer holding rate |
| L | Supplier lead time |
| E | Total echelon inventory position before placing an order |
| q | Supplier order quantity, q ≥ 0 |
| E + q | Order-up-to target on a date with a positive order |
| g | Unrestricted optimal long-run expected average cost |
| g<sub>J</sub>(ξ) | Infimum average cost from finite initial state ξ over lists of at most J targets and all feasible policies using them |
| h<sub>L</sub> | Critical warehouse holding rate defined through the free-reallocation bound |

A list is selected in advance and fixed over time. A controller may choose any feasible target from it, skip an order even below all its targets, use history-dependent randomization, and optimize all nonnegative dispatches subject to available stock.

## Main results

### 1. A critical holding rate and exact optimality of one target

The paper identifies a threshold h<sub>L</sub> from the expected marginal value of a shortfall near the upper end of lead-time demand. For every admissible rate h, the physical inventory system attains the free-reallocation lower bound exactly when h ≤ h<sub>L</sub>.

Throughout **0 < h ≤ h<sub>L</sub>**, a single base-stock target with suitable dispatches is optimal from every finite physical initial state. This is an exact characterization of when the relaxed bound is attained; it is stronger than a performance guarantee for a fixed heuristic.

**Proposition 3.1 and Theorem 2.3** · [article, pp. 7–11](reproduction/paper/warehouse-targets.pdf#page=7)

### 2. A continuum of optimal order targets appears above the threshold

Under the two interiority conditions in equation (2.15), there is a right neighborhood of h<sub>L</sub> in which the reduced model has a unique optimal invariant state-action law of finite first moment. The support of its positive-order target measure contains a nondegenerate interval.

In this same neighborhood, for every fixed finite list size J ≥ 1 and every finite physical initial state ξ,

> g<sub>J</sub>(ξ) > g.

Thus **no finite target list attains optimal cost**, even with unrestricted history-dependent selection, skips and optimized dispatch decisions.

**Theorem 2.3** · [article, p. 7](reproduction/paper/warehouse-targets.pdf#page=7)

### 3. The exact order of the cost of finite lists

Assume additionally that each demand distribution has a continuous, strictly positive density on its entire closed support. In a possibly smaller right neighborhood, the optimal positive-order target measure has a nonzero absolutely continuous component. For each fixed warehouse rate in that neighborhood, there are positive finite constants c and C, independent of J and ξ, such that

> c / J² ≤ g<sub>J</sub>(ξ) − g ≤ C / J², for every J ≥ 2.

The lower bound applies to arbitrary feasible finite-list policies, even if their state laws differ from that of the optimum. The matching upper bound constructs a feasible rounded policy that respects stock availability and preserves zero orders where needed. This is a two-sided **dynamic control** result, not simply a static approximation of a given target distribution.

**Theorem 2.4** · [article, p. 8](reproduction/paper/warehouse-targets.pdf#page=8)

### 4. Long supplier lead times change the threshold

The companion supplement proves that, with fixed retail data, the critical holding rate decreases faster than any fixed exponential rate as L increases: its L-th root tends to zero. Under additional density assumptions it derives a sharp first-moment equivalent and a further gamma-function equivalent from the demand shortfalls.

**Proposition 1** · [lead-time supplement](reproduction/supplement/lead-time.pdf)

## Significance and scope

The results establish a qualitative change in the complexity of an optimal inventory policy: a single replenishment target suffices on one side of a critical rate, while immediately on the other side, under specified conditions, unrestricted optimal control uses a continuum and every finite list has a strictly positive cost. The inverse-square law gives the quantitative rate at which additional order targets close that gap.

The right-hand conclusions require both interiority inequalities in (2.15): the threshold is strictly below all retail holding rates, and the relaxed allocation remains strictly positive at every retailer after the specified maximal lead-time-demand event. The inverse-square rate additionally requires the density conditions in Theorem 2.4. All assertions just above the threshold are local in the holding rate. The proofs fix the retailer count and establish the order of the finite-list loss; the constants can depend on the instance and warehouse rate.

## Reproduction

| Resource | Contents |
| --- | --- |
| [Article](reproduction/paper/warehouse-targets.pdf) and [LaTeX sources](reproduction/paper/main.tex) | Complete analytical proofs |
| [Supplement](reproduction/supplement/lead-time.pdf) and [source](reproduction/supplement/lead-time.tex) | Threshold asymptotics |
| [Scientific archive](artifacts/warehouse-order-targets.tar.gz) and [SHA-256](artifacts/warehouse-order-targets.tar.gz.sha256) | Exact article, supplement, sources and finite calculation checks |
| [Reproducibility guide](reproduction/README.md) | Dependency list, clean build, integrity and arithmetic checks |

From the repository root, run:

```sh
cd reproduction
sha256sum --check --strict SHA256SUMS
python3 -B tools/check_edits.py | diff -u evidence/editorial-checks.txt -
bash tools/build.sh
```

The paper and supplement contain analytical proofs. The independently reproducible finite checks concern specified algebraic identities and examples; they do not replace the optimal-control or asymptotic arguments.

## Lean formalization



The [Lean project](formalization/README.md) contains closed proofs of all four selected principal results: Proposition 3.1, Theorems 2.3–2.4 and Supplement Proposition 1. Its 127 checked proof roots include 106 supporting propositions, four assembly implications, eleven groups and two aggregate results. The local proofs use only the three standard Lean axioms. The pinned protected verification runs through GitHub Actions; the badge reflects its actual status.

The original Lean development is licensed under [Apache-2.0](formalization/LICENSE). The article and supplement remain CC BY 4.0.

## Citation, disclosure and license

Haibo Lu, *From one warehouse order target to a continuum* (2026), Shanghai Institute of Technology.

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

The article and supplement, including their LaTeX sources, are licensed under [CC BY 4.0](PAPER-LICENSE.md). Referenced and separately credited materials retain their existing rights. The original Lean code is separately licensed under Apache-2.0; see [license scope](LICENSE-SCOPE.md). Existing scientific verification scripts retain their original terms.
