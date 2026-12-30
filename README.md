# Non-homogeneous random processes on trees with polynomial growth

[![Lean verification](https://github.com/tuan-minh-nguyen/RWRE-on-general-trees/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/RWRE-on-general-trees/actions/workflows/verification.yml)
[![Statement check](https://github.com/tuan-minh-nguyen/RWRE-on-general-trees/actions/workflows/statements.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/RWRE-on-general-trees/actions/workflows/statements.yml)

Lean formalisation of the theorems, lemmas and propositions of the manuscript
*Non-homogeneous random processes on trees with polynomial growth* by
Andrea Collevecchio, [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/)
and Jack Thatcher.

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

The verification table follows the manuscript in `paper/main.tex`, version of 30 December 2026.

## Model

Let $\mathcal T=(V,E)$ be an infinite locally finite tree with root $\rho$. We write
$\lvert v\rvert$ for the distance between $v$ and $\rho$, $v^{-1}$ for the parent of
$v\ne\rho$, $\mathcal N_v$ for the set of the neighbours of $v$, and
$\lvert e\rvert=\lvert v\rvert$ for the edge $e=\lbrace v^{-1},v\rbrace$.

A random environment consists of independent random probability vectors $\omega_v$, $v\in V$.
The components of $\omega_v$ are the numbers $\omega_{v,u}$ for $u\in\mathcal N_v$, which are
positive almost surely. For a fixed environment $\omega$, let $\mathbf X=(X_n)$ be the Markov chain on $V$ that jumps
from $v$ to its neighbour $u$ with probability $\omega_{v,u}$. We say that $\mathbf X$ is almost surely
recurrent, transient and so on if it has this property for almost every environment. For $e=\lbrace v^{-1},v\rbrace$ we set

```math
A_e=\frac{\omega_{v^{-1},v}}{\omega_{v^{-1},v^{-2}}}\quad\text{if }|v|\ge2,\qquad A_e=\omega_{\rho,v}\quad\text{if }|v|=1.
```

Let $\Pi$ be the set of all cutsets, that is, of the minimal sets of edges that separate the
root from infinity, and let $M_n$ be the number of vertices at distance $n$ from the root.
The branching-ruin number and the polynomial growth exponent of the tree are

```math
\mathrm{br_r}(\mathcal T)=\sup\Big\{\lambda>0:\inf_{\pi\in\Pi}\sum_{e\in\pi}|e|^{-\lambda}>0\Big\},\qquad
\mathrm{gr_p}(\mathcal T)=\limsup_{n\to\infty}\frac{\log\big(\frac1n\sum_{k=1}^nM_k\big)}{\log n}.
```

They are the Hausdorff dimension and, if the tree has no leaves, the upper Minkowski dimension of
the boundary of $\mathcal T$ with the metric $d(\xi,\eta)=1/\lvert e\rvert$, where $e$ is the last
common edge of the rays $\xi$ and $\eta$, and $d(\xi,\eta)=1$ if they have no common edge.

## Theorem 1.1 — Criteria for recurrence and transience

For $x\in\mathbb R$ let

```math
\overline\varphi(x)=\limsup_{n\to\infty}\max_{|e|=n}|e|\log\mathbb E[A_e^x],\qquad
\underline\varphi(x)=\liminf_{n\to\infty}\min_{|e|=n}|e|\log\mathbb E[A_e^x],
```

```math
\overline q=\sup_{x\in[0,1]}\big(x-\overline\varphi(x)\big),\qquad
\underline q=\sup_{x\in[0,1]}\big(x-\underline\varphi(x)\big).
```

The process $\mathbf X$ is almost surely recurrent if $\mathrm{br_r}(\mathcal T)\lt\overline q$. It is almost surely transient if $\mathrm{br_r}(\mathcal T)\gt\underline q$ and $\overline\varphi(x)\lt\infty$ for every $x\in[0,1)$.

**Corollary 1.2** (sharp phase transition). Let $\varphi:\mathbb R\to(-\infty,\infty]$ be a proper, lower semicontinuous, convex function with $\varphi(0)=0$ that is finite on $[0,1]$, and suppose that $\underline\varphi(x)=\overline\varphi(x)=\varphi(x)$ for every $x$ with $\varphi(x)\lt\infty$. Let $q=\sup_{x\in[0,1]}(x-\varphi(x))$. Then $\mathbf X$ is almost surely transient if $\mathrm{br_r}(\mathcal T)\gt q$, and almost surely recurrent if $\mathrm{br_r}(\mathcal T)\lt q$.

## Theorem 1.4 — Asymptotically zero drift

Let $B_e=\log A_e$, and let $\mathcal P_e$ be the set of the edges on the path from the root to $e$. Let $\mathcal T_\infty$ be the subtree that is obtained from $\mathcal T$ by recursively removing all leaves other than $\rho$.

**Assumption 1.3.** (a) There is $\alpha\in\mathbb R$ such that $\max_{\lvert e\rvert=n}\lvert n\mathbb E[B_e]+\alpha\rvert\to0$. (b) For each $\delta\gt0$ there are $m\in\mathbb N$ and $K\gt0$ such that for $\lvert e\rvert\ge m$ and $j\ge3$

```math
\big|\mathbb E\big[(B_e-\mathbb E[B_e])^j\big]\big|\le K\,\mathrm{Var}(B_e)\,j!\,\delta^{-j}.
```

(c) We have $\max_{\lvert e\rvert=n}\sum_{\sigma\in\mathcal P_e}\mathrm{Var}(B_\sigma)=o(\log n)$. (d) If $m_k$ is the maximum of $\mathrm{Var}(B_e)$ over the edges $e$ of $\mathcal T_\infty$ with $\lvert e\rvert=k$, then $\sum_{k=1}^nm_k=o(\log n)$.

**(a)** Suppose that $\mathrm{gr_p}(\mathcal T)\lt\infty$ and that Assumption 1.3(a)–(c) holds. Then $\mathbf X$ is almost surely

* transient if $\alpha\lt\mathrm{br_r}(\mathcal T)-1$, and recurrent if $\alpha\gt\mathrm{br_r}(\mathcal T)-1$;
* null recurrent if $\mathrm{br_r}(\mathcal T)-1\lt\alpha\lt\mathrm{gr_p}(\mathcal T)+1$, and positive recurrent if $\alpha\gt\mathrm{gr_p}(\mathcal T)+1$.

**(b)** Suppose in addition that Assumption 1.3(d) holds, and that $\mathcal T$ satisfies the conditions (6) and (7) of [the manuscript](paper/main.tex#L226) on the numbers of children in $\mathcal T_\infty$ and on the depth of the finite branches. Then $\mathbf X$ is almost surely

* strongly transient if $\alpha\lt2\mathrm{br_r}(\mathcal T)-\mathrm{gr_p}(\mathcal T)-3$;
* weakly transient if $2\mathrm{br_r}(\mathcal T)-\mathrm{gr_p}(\mathcal T)-3\lt\alpha\lt\mathrm{br_r}(\mathcal T)-1$.

A transient process is strongly transient if, for the walk that starts at the root, the expectation of the return time $\tau^+$ to the root, conditional on $\tau^+\lt\infty$, is finite, and weakly transient otherwise.

## Theorem 1.5 — Edge-reinforced random walks

Let $\mathbf Y=(Y_n)$ be the edge-reinforced random walk on $\mathcal T$ that starts at the root and has the transition probabilities

```math
\mathbb P(Y_{n+1}=x\mid Y_1,\dots,Y_n)=\mathbf 1_{\{x\sim Y_n\}}\frac{1+\delta(Y_n)\,\Xi_n(Y_n,x)}{\sum_{v\in\mathcal N_{Y_n}}\big(1+\delta(Y_n)\,\Xi_n(Y_n,v)\big)},
```

where $\delta(v)\gt0$ and $\Xi_n(e)$ is the number of traversals of the edge $e$ up to time $n$. Suppose that $\max_{\lvert v\rvert=n}\lvert n\delta(v)-\beta\rvert\to0$ for some $\beta\gt0$. Then $\mathbf Y$ is almost surely recurrent if $\mathrm{br_r}(\mathcal T)\lt q_\beta$ and almost surely transient if $\mathrm{br_r}(\mathcal T)\gt q_\beta$, where

```math
q_\beta=\begin{cases}1-\beta, & 0<\beta\le\frac13,\\[2mm]\dfrac{(1+\beta)^2}{8\beta}, & \beta>\frac13.\end{cases}
```

## Theorem 1.6 — Vertex-reinforced jump processes

Suppose that the branching number of $\mathcal T$ is finite. Let $\mathbf Z=(Z_t)$ be the vertex-reinforced jump process on $\mathcal T$ with the initial values $\ell_v\gt0$: it starts at the root, and at time $t$ it jumps to a neighbour $v$ of $Z_t$ with the rate

```math
L(v,t)=\ell_v+\int_0^t\mathbf 1_{\{Z_s=v\}}\,\mathrm ds.
```

Suppose that $\max_{\lvert v\rvert=n}\lvert\ell_v/\sqrt n-\gamma\rvert\to0$ for some $\gamma\gt0$. Then $\mathbf Z$ is almost surely recurrent if $\mathrm{br_r}(\mathcal T)\lt\frac1{8\gamma^2}$ and almost surely transient if $\mathrm{br_r}(\mathcal T)\gt\frac1{8\gamma^2}$.

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

All theorems, lemmas, propositions and the corollary of the manuscript, including those in the
appendix, are formalised in full. The Lean proofs follow the arguments of the manuscript, apart
from the [differences](docs/PROOF.md#differences-from-the-manuscript) that are listed in
docs/PROOF.md. The main ones concern results that the manuscript cites from the literature.
[docs/PROOF.md](docs/PROOF.md) also lists the Lean declarations for the individual steps of the
proofs.

The library contains no `sorry`, project-defined axioms or `native_decide`.

For the exact statements and their comparison with the manuscript, see
[docs/STATEMENT.md](docs/STATEMENT.md). The [proof graph](docs/PROOF-GRAPH.md)
records textual dependencies in the manuscript, not verification of the proofs.

### Verification status

**Formalised** denotes a verified Lean proof. The correspondence between the manuscript and Lean is an agent review, not a machine check of the manuscript prose. The statements of the theorems in terms of Mathlib are in [Theorems.lean](StatementCheck/Theorems.lean), and those of the lemmas and propositions are in [Lemmas.lean](StatementCheck/Lemmas.lean).

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Criteria for recurrence and transience](paper/main.tex#L174) | **Formalised**. [Recurrence](RWRETrees/Main/Recurrence.lean) · [Transience](RWRETrees/Main/Transience.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Corollary 1.2 · Sharp phase transition](paper/main.tex#L182) | **Formalised**. [Corollary](RWRETrees/Main/Criterion.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.4(a) · Recurrence and transience, null and positive recurrence](paper/main.tex#L226) | **Formalised**. [Theorem](RWRETrees/Main/PhaseTransition.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.4(b) · Strong and weak transience](paper/main.tex#L226) | **Formalised**. [Theorem](RWRETrees/Main/PhaseTransition.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.5 · Edge-reinforced random walks](paper/main.tex#L262) | **Formalised**. [Theorem](RWRETrees/Main/EdgeReinforced.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.6 · Vertex-reinforced jump processes](paper/main.tex#L293) | **Formalised**. [Theorem](RWRETrees/Main/VertexReinforced.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Section 1.1 · Trees, random environments and reinforced processes](paper/main.tex#L99) | **Formalised**. [Definitions](StatementCheck/Definitions.lean) · [Rooted trees](RWRETrees/Tree/Basic.lean) · [Cutsets](RWRETrees/Tree/Ray.lean) · [Growth](RWRETrees/Tree/Growth.lean) · [Quenched law](RWRETrees/Walk/Environment.lean) · [Random environments](RWRETrees/RandomEnv/Basic.lean) · [Assumption 1.3](RWRETrees/AsymptoticDrift/Assumption.lean) · [Edge-reinforced random walk](RWRETrees/Reinforced/EdgeReinforced.lean) · [Vertex-reinforced jump process](RWRETrees/Reinforced/VertexReinforced.lean) and its [transition law](RWRETrees/Reinforced/TransitionLaw.lean) · [Examples](StatementCheck/Examples.lean) |
| [Proposition 2.1 · Conductances](paper/main.tex#L482) | **Formalised**. [Proposition and proof](RWRETrees/Walk/Conductance.lean) |
| [Proposition 2.2 · Lyapunov functions](paper/main.tex#L512) | **Formalised**. [Flows](RWRETrees/Tree/Flow.lean) · [Martingale](RWRETrees/Walk/Martingale.lean) · [Proposition and proof](RWRETrees/Walk/Lyapunov.lean) |
| [Section 2.2 · The Hausdorff dimension of the boundary](paper/main.tex#L545) | **Formalised**. [Metric](RWRETrees/Appendix/BoundaryMetric.lean) · [Hausdorff dimension](RWRETrees/Appendix/Hausdorff.lean) |
| [Propositions 2.3 and 2.4 · Dirichlet energy](paper/main.tex#L578) | **Formalised**. [Propositions and proofs](RWRETrees/Tree/BoundaryMeasure.lean) |
| [Proposition 2.5 · The branching-ruin number and flows](paper/main.tex#L637) | **Formalised**. [Max-flow min-cut theorem](RWRETrees/Tree/Flow.lean) · [Proposition](RWRETrees/Tree/Growth.lean) |
| [Propositions 2.6 and 2.7 · Conditioned walks and strong transience](paper/main.tex#L673) | **Formalised**. [Return times](RWRETrees/Walk/ReturnTime.lean) · [Propositions and proofs](RWRETrees/Walk/DoobTransform.lean) |
| [Lemma 3.1 · Quasi-independent percolation](paper/main.tex#L713) | **Formalised**. [Lemma and proof](RWRETrees/Percolation/SecondMoment.lean) |
| [Proposition 3.2 · The branching number of an infinite cluster](paper/main.tex#L721) | **Formalised**. [Quasi-independence](RWRETrees/Percolation/QuasiIndependent.lean) · [Parts (a) and (b)](RWRETrees/Percolation/BranchingNumber.lean) |
| [Propositions 4.1 and 4.2 · Functional large deviation bounds](paper/main.tex#L790) | **Formalised**. [Maximal inequalities](RWRETrees/LargeDeviation/Maximal.lean) · [Change of measure](RWRETrees/LargeDeviation/ChangeOfMeasure.lean) · [Propositions](RWRETrees/LargeDeviation/Functional.lean) |
| [Theorem 4.3 · Lower bound for paths](paper/main.tex#L846) | **Formalised**. [Convexity](RWRETrees/LargeDeviation/Convexity.lean) · [Rate function](RWRETrees/LargeDeviation/RateFunction.lean) · [Theorem](RWRETrees/LargeDeviation/PathBound.lean) |
| [Proposition 4.4 · Sums of resistances](paper/main.tex#L930) | **Formalised**. [Proposition and proof](RWRETrees/LargeDeviation/Kappa.lean) |
| [Lemma 4.5 · Mapping to a tree with exponential growth](paper/main.tex#L974) | **Formalised**. [Lemma and proof](RWRETrees/Tree/Power.lean) |
| [Section 4.3 · Proof of recurrence in Theorem 1.1](paper/main.tex#L1000) | **Formalised**. [Exponents](RWRETrees/RandomEnv/Exponents.lean) · [Proof](RWRETrees/Main/Recurrence.lean) |
| [Lemma 4.6 · Conductances along a path](paper/main.tex#L1033) | **Formalised**. [Lemma and proof](RWRETrees/RandomEnv/Block.lean) |
| [Section 4.4 · Proof of transience in Theorem 1.1](paper/main.tex#L1058) | **Formalised**. [Proof](RWRETrees/Main/Transience.lean) |
| [Proposition 5.1 · Concentration of conductances](paper/main.tex#L1126) | **Formalised**. [Exponential moments](RWRETrees/AsymptoticDrift/ExpMoment.lean) · [Proposition](RWRETrees/AsymptoticDrift/Concentration.lean) |
| [Lemma 5.2 · Hitting probabilities](paper/main.tex#L1176) | **Formalised**. [Finite branches](RWRETrees/Tree/Core.lean) · [Recursion for the hitting probabilities](RWRETrees/Walk/CoreHitting.lean) · [Resistances](RWRETrees/AsymptoticDrift/Resistance.lean) · [Moments of ratios](RWRETrees/AsymptoticDrift/HittingMoments.lean) · [Lemma](RWRETrees/AsymptoticDrift/HittingOrder.lean) |
| [Sections 5.3 to 5.5 · Proof of Theorem 1.4](paper/main.tex#L1341) | **Formalised**. [Conductances of polynomial order](RWRETrees/AsymptoticDrift/Criteria.lean) · [Proof](RWRETrees/Main/PhaseTransition.lean) |
| [Lemma 6.1 · Dirichlet random environment](paper/main.tex#L1406) | **Formalised**. [Dirichlet distribution](RWRETrees/Distributions/Dirichlet.lean) · [Random environment](RWRETrees/Reinforced/DirichletEnv.lean) · [Traversals](RWRETrees/Reinforced/Crossings.lean) · [Pólya urns and lemma](RWRETrees/Reinforced/PolyaUrn.lean) |
| [Section 6 · Proof of Theorem 1.5](paper/main.tex#L1426) | **Formalised**. [Stirling's approximation](RWRETrees/Appendix/Stirling.lean) · [Proof](RWRETrees/Main/EdgeReinforced.lean) |
| [Lemma 7.1 · Non-explosion](paper/main.tex#L1497) | **Formalised**. [Lemma and proof](RWRETrees/Reinforced/NonExplosion.lean) |
| [Lemma 7.2 · Mixture of Markov jump processes](paper/main.tex#L1534) | **Formalised**. [Time change](RWRETrees/Reinforced/TimeChange.lean) · [Densities](RWRETrees/Reinforced/Mixture.lean) · [Equality of the laws](RWRETrees/Reinforced/MixtureLaw.lean) · [Processes in continuous time](RWRETrees/Reinforced/VertexExistence.lean) |
| [Section 7 · Proof of Theorem 1.6](paper/main.tex#L1537) | **Formalised**. [Inverse Gaussian distribution](RWRETrees/Distributions/InverseGaussian.lean) · [Discrete-time process](RWRETrees/Reinforced/JumpChain.lean) · [Comparison walks](RWRETrees/Reinforced/ComparisonWalks.lean) · [Truncated moments](RWRETrees/Distributions/TruncatedMoments.lean) · [Proof](RWRETrees/Main/VertexReinforced.lean) |
| [Lemma A.1 · Dirichlet series](paper/main.tex#L1611) | **Formalised**. [Lemma and proof](RWRETrees/Appendix/DirichletSeries.lean) |
| [Proposition B.1 · The upper Minkowski dimension](paper/main.tex#L1621) | **Formalised**. [Proposition and proof](RWRETrees/Appendix/Minkowski.lean) |
| [Lemma B.2 · Growth of the levels](paper/main.tex#L1670) | **Formalised**. [Lemma and proof](RWRETrees/Tree/Growth.lean) |
| [Lemma C.1 · Tails of the zeta series](paper/main.tex#L1692) | **Formalised**. [Lemma and proof](RWRETrees/Appendix/ZetaSum.lean) |

### External inputs

There are none: no theorem from the literature is assumed in Lean. The results that the manuscript cites are treated as follows.

| Result cited in the manuscript | Lean status |
| --- | --- |
| Lyons and Peres, *Probability on trees and networks*, 2016, Theorem 3.1, the max-flow min-cut theorem (proofs of [Proposition 2.5](paper/main.tex#L644), [Proposition 3.2(b)](paper/main.tex#L734) and [Theorem 1.1](paper/main.tex#L1058)) | **Formalised**. [Flow.lean](RWRETrees/Tree/Flow.lean) |
| Lyons and Peres, 2016, Theorem 5.19 ([Lemma 3.1](paper/main.tex#L713)) | **Formalised**. [SecondMoment.lean](RWRETrees/Percolation/SecondMoment.lean) |
| Lo, Menshikov and Wade, *Strong transience for one-dimensional Markov chains with asymptotically zero drifts*, 2024, Lemma 4.1 ([Proposition 2.6](paper/main.tex#L673)) | **Formalised** for the walk on the tree. [DoobTransform.lean](RWRETrees/Walk/DoobTransform.lean) |
| Kemeny, Snell and Knapp, *Denumerable Markov chains*, 1976, Proposition 9-131 ([Proposition 2.7](paper/main.tex#L680), [Section 5.4](paper/main.tex#L1366)) | **Formalised** for the walk on the tree. [ReturnTime.lean](RWRETrees/Walk/ReturnTime.lean) |
| Dembo and Zeitouni, *Large deviations techniques and applications*, 1998, Lemma 2.2.5 and the proof of Theorem 2.3.6 ([proof of Proposition 4.2](paper/main.tex#L821)) | **Formalised** for the measures in this proof. [ChangeOfMeasure.lean](RWRETrees/LargeDeviation/ChangeOfMeasure.lean), [Functional.lean](RWRETrees/LargeDeviation/Functional.lean). The derivative of the logarithmic moment generating function is taken from Mathlib. |
| Bernstein's inequality ([proof of Proposition 5.1](paper/main.tex#L1132)) | The bound (42) is **formalised** with the argument of the manuscript. [Concentration.lean](RWRETrees/AsymptoticDrift/Concentration.lean) |
| Renlund, *Reinforced random walk*, 2005, Theorem 2.4.2 ([proof of Lemma 6.1](paper/main.tex#L1413)) | **Formalised** for the urns in this proof. [PolyaUrn.lean](RWRETrees/Reinforced/PolyaUrn.lean) |
| Renlund, 2005, page 25, the moments of the ratio of two components of a Dirichlet vector ([proof of Theorem 1.5](paper/main.tex#L1426)) | **Formalised**. [Dirichlet.lean](RWRETrees/Distributions/Dirichlet.lean) |
| Chen and Zeng, *Speed of vertex-reinforced jump process on Galton–Watson trees*, 2018, Theorem 3 ([Lemma 7.2](paper/main.tex#L1534)) | **Formalised** for trees. [MixtureLaw.lean](RWRETrees/Reinforced/MixtureLaw.lean) |
| Abramowitz and Stegun, *Handbook of mathematical functions*, 1966, formulas 6.1.41 and 9.7.2 ([Section 6](paper/main.tex#L1426), [Section 7](paper/main.tex#L1537)) | **Formalised** for real arguments. [Stirling.lean](RWRETrees/Appendix/Stirling.lean), [BesselK.lean](RWRETrees/Appendix/BesselK.lean). The formula 9.6.24 is the definition of the Bessel function. |
| Hardy and Riesz, *The general theory of Dirichlet's series*, Theorem 7 ([Lemma A.1](paper/main.tex#L1611)) | **Formalised**. [DirichletSeries.lean](RWRETrees/Appendix/DirichletSeries.lean) |
| Pearson and Bellissard, *Noncommutative Riemannian geometry and diffusion on ultrametric Cantor sets*, 2009, Theorem 2 ([Proposition B.1](paper/main.tex#L1621)) | **Formalised** for trees. [Minkowski.lean](RWRETrees/Appendix/Minkowski.lean) |

### What the badges report

| Badge | Confirmed by the workflow | Not confirmed |
| --- | --- | --- |
| [Lean verification](.github/workflows/verification.yml) | From a fresh checkout, Lean accepts every proof in the repository in two passes, and the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. | That the theorems say the same as the manuscript. The compiled files of Mathlib are downloaded and not checked again. |
| [Statement check](.github/workflows/statements.yml) | The theorems, lemmas and propositions, written out in terms of Mathlib in [StatementCheck](StatementCheck/Theorems.lean), follow from the library. The passages of the manuscript, the text of these statements and definitions, and the meaning that Lean gives to them are the ones that were compared in [docs/STATEMENT.md](docs/STATEMENT.md). | The comparison itself. It was made by AI agents, as described [here](docs/STATEMENT.md#how-the-comparison-was-made), and can be repeated by reading the two texts. |

The second badge fails if one of the recorded passages of the manuscript or one of the statements
is changed. It presupposes the first one, which covers the proofs of the library.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
bash scripts/check_all.sh
bash scripts/check_statements.sh
```

```text
scripts/check_all.sh
  lake build --wfail                    both libraries, with warnings as errors
  scripts/check_sources.py              search for placeholders, options, attributes and new syntax
  scripts/check_library_root.py         every module is reachable from the roots
  scripts/axioms.lean                   an axiom scan over the whole repository
  scripts/kernel_replay.sh              a second pass of the kernel over all compiled proofs
  scripts/build_proof_graph.py          the proof graph against the manuscript
  scripts/check_doc_links.py            links to files and to lines of the manuscript
  scripts/check_markdown_math.py        formulas in the documents
  scripts/check_declarations.py         the declarations named in the documents exist

scripts/check_statements.sh
  lake build --wfail StatementCheck     the statements, with warnings as errors
  scripts/check_sources.py              as above
  scripts/statement_check.lean          the statements use Mathlib and Definitions.lean only and
                                        follow from the library
  scripts/kernel_replay.sh              a second pass of the kernel over the statements
  scripts/check_statements.py           the compared texts and their meaning are unchanged
  scripts/print_statements.lean         the statements as Lean understands them, for the last check
```

The axiom scan is the gate against an unnoticed `sorry`: it imports the library
in a fresh process, follows all constants that occur in the proofs, and fails if
it meets an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Both workflows run on pushes and pull requests to `main` and can be started manually.

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript: `main.tex`, `refs.bib` and `main.pdf` |
| `RWRETrees/` | the Lean library: trees, flows and cutsets in `Tree/`, the walk in a fixed environment in `Walk/`, percolation in `Percolation/`, sums of independent random variables in `LargeDeviation/`, random environments in `RandomEnv/`, Section 5 in `AsymptoticDrift/`, the reinforced processes in `Markov/`, `Distributions/` and `Reinforced/`, the appendix and the special functions in `Appendix/`, and the proofs of the theorems in `Main/` |
| `StatementCheck/` | the statements of the manuscript in terms of Mathlib, characterisations of the definitions, and examples that satisfy the assumptions |
| `docs/` | the statements and their comparison, the correspondence of the proofs, and the proof graph |
| `scripts/` | the checks |

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
