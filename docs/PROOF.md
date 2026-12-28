# The proofs of the manuscript in Lean

The Lean proofs follow the arguments of [paper/main.tex](../paper/main.tex#L94). The tables below list, for the steps of these arguments, the Lean declarations that contain them. The numbers (1)–(65) are the equation numbers in [paper/main.pdf](../paper/main.pdf). The names are relative to the namespace `RWRETrees`. The section [Differences from the manuscript](#differences-from-the-manuscript) describes the places where a Lean proof differs from the text, and the proofs of the results that the manuscript cites.

`scripts/check_declarations.py` checks that each declaration exists in the linked file. That it corresponds to the step in the first column is a reading of the two texts, not a machine check. The tables were written by the AI agent that wrote the Lean code. Two other agents then compared the proofs in Lean with the manuscript, step by step; see [How the comparison was made](STATEMENT.md#how-the-comparison-was-made).

## Conventions

| Manuscript | Lean |
| --- | --- |
| The tree $\mathcal T=(V,E)$ with the root $\rho$, $v^{-1}$, $\lvert v\rvert$ | [`RootedTree`](../RWRETrees/Tree/Basic.lean): the parent of each vertex, the level and the children. A tree in the sense of Mathlib defines such a tree: [`RootedTree.ofGraph`](../RWRETrees/Tree/Graph.lean), [`RootedTree.nbrs_ofGraph`](../RWRETrees/Tree/Graph.lean), [`RootedTree.isTree_of_adj_iff`](../RWRETrees/Tree/Graph.lean) |
| An edge $e=\lbrace v^{-1},v\rbrace$ | its endpoint $v\ne\rho$, so that $\lvert e\rvert=\lvert v\rvert$: [`RootedTree.Edge`](../RWRETrees/Tree/Edge.lean) |
| $u\le v$, the edges in $\mathcal P_v$, the level $n$ | [`RootedTree.IsAnc`](../RWRETrees/Tree/Basic.lean), [`RootedTree.path`](../RWRETrees/Tree/Basic.lean), [`RootedTree.levelSet`](../RWRETrees/Tree/Basic.lean) |
| Rays, cutsets, and $\inf_{\pi\in\Pi}\sum_{e\in\pi}w(e)$ | [`RootedTree.Ray`](../RWRETrees/Tree/Ray.lean), [`RootedTree.IsCutset`](../RWRETrees/Tree/Ray.lean), [`RootedTree.minCut`](../RWRETrees/Tree/Ray.lean) |
| $\mathrm{br_r}(\mathcal T)$, $\mathrm{br}(\mathcal T)$, $\mathrm{gr_p}(\mathcal T)$ in (1), (2), (3) | [`RootedTree.brr`](../RWRETrees/Tree/Growth.lean), [`RootedTree.br`](../RWRETrees/Tree/Growth.lean), [`RootedTree.grp`](../RWRETrees/Tree/Growth.lean) |
| An environment $\omega$, the quenched law $P_{\omega,v}$ | [`Env`](../RWRETrees/Walk/Environment.lean), [`Env.law`](../RWRETrees/Walk/Environment.lean) |
| Recurrence and transience, positive and null recurrence, strong and weak transience | [`Env.IsRecurrent`](../RWRETrees/Walk/Recurrence.lean), [`Env.IsTransient`](../RWRETrees/Walk/Recurrence.lean), [`Env.IsPositiveRecurrent`](../RWRETrees/Walk/ReturnTime.lean), [`Env.IsNullRecurrent`](../RWRETrees/Walk/ReturnTime.lean), [`Env.IsStronglyTransient`](../RWRETrees/Walk/DoobTransform.lean), [`Env.IsWeaklyTransient`](../RWRETrees/Walk/DoobTransform.lean) |
| A random environment, the annealed law | [`IsRandomEnv`](../RWRETrees/RandomEnv/Basic.lean), [`annealedLaw`](../RWRETrees/RandomEnv/Annealed.lean) |
| $A_e$ in (4), $c_\omega(e)$ in (9), $h_\omega(v)$ | [`Env.ratio`](../RWRETrees/Walk/Conductance.lean), [`Env.cond`](../RWRETrees/Walk/Conductance.lean), [`Env.hitRoot`](../RWRETrees/Walk/Environment.lean) |
| $\overline\varphi$, $\underline\varphi$, $\overline q$, $\underline q$ | [`upperPhi`](../RWRETrees/RandomEnv/Exponents.lean), [`lowerPhi`](../RWRETrees/RandomEnv/Exponents.lean), [`upperQ`](../RWRETrees/RandomEnv/Exponents.lean), [`lowerQ`](../RWRETrees/RandomEnv/Exponents.lean) |

## Basic facts on trees and on the walk

These facts are used in the manuscript without a proof.

| Manuscript | Lean |
| --- | --- |
| A set of edges is a cutset if and only if each ray crosses it exactly once and each of its edges lies on a ray | [`RootedTree.IsCutset.existsUnique`](../RWRETrees/Tree/Ray.lean), [`RootedTree.IsCutset.exists_ray`](../RWRETrees/Tree/Ray.lean), [`RootedTree.isCutset_of_existsUnique`](../RWRETrees/Tree/Ray.lean) |
| The cutsets are finite and $\Pi$ is countable | [`RootedTree.IsCutset.finite`](../RWRETrees/Tree/Ray.lean), [`RootedTree.countable_setOf_isCutset`](../RWRETrees/Tree/Ray.lean) |
| The second formula in (3) | [`RootedTree.grp_add_one_eq`](../RWRETrees/Tree/Growth.lean) |
| $\mathrm{gr_p}(\mathcal T)+1$ is the abscissa of convergence of $\mathcal M(s)=\sum_nM_nn^{-s}$ | [`RootedTree.abscissa_levelCard`](../RWRETrees/Tree/Growth.lean), [`RootedTree.summable_levelCard_of_lt`](../RWRETrees/Tree/Growth.lean), [`RootedTree.not_summable_levelCard_of_lt`](../RWRETrees/Tree/Growth.lean) |
| The max-flow min-cut theorem, Theorem 3.1 of Lyons and Peres | [`RootedTree.exists_flow_eq_minCut`](../RWRETrees/Tree/Flow.lean), [`RootedTree.Flow.strength_le_minCut`](../RWRETrees/Tree/Flow.lean) |
| Either $\mathbf X$ is recurrent or it is transient, and this does not depend on the starting point | [`Env.isRecurrent_iff`](../RWRETrees/Walk/Recurrence.lean), [`Env.isTransient_iff`](../RWRETrees/Walk/Recurrence.lean), [`Env.isTransient_or_isRecurrent`](../RWRETrees/Walk/Recurrence.lean) |
| The random variables $A_e$ on a ray are independent | [`IsRandomEnv.iIndepFun_ratio`](../RWRETrees/RandomEnv/Independence.lean) |

## Section 2.1 · Flows and Lyapunov functions

| Manuscript | Lean |
| --- | --- |
| **[Proposition 2.1](../paper/main.tex#L337)** | [`Env.hasConductance_cond`](../RWRETrees/Walk/Conductance.lean) |
| [Definition 1](../paper/main.tex#L343), the strength of a flow, unit flows | [`RootedTree.Flow`](../RWRETrees/Tree/Flow.lean), [`RootedTree.Flow.strength`](../RWRETrees/Tree/Flow.lean), [`RootedTree.Flow.IsUnit`](../RWRETrees/Tree/Flow.lean) |
| The Lyapunov function (10) | [`RootedTree.lyapunov`](../RWRETrees/Walk/Lyapunov.lean) |
| (11), $f_{\omega,\theta}$ is harmonic by the node law | [`Env.lyapunov_eq_sum`](../RWRETrees/Walk/Lyapunov.lean) |
| The martingale $Y_n=\phi(X_{n\wedge\tau})$ for $\phi=\sup f_{\omega,\theta}-f_{\omega,\theta}$ | [`Env.martingale_stoppedProcess`](../RWRETrees/Walk/Martingale.lean) |
| $\phi(u_0)\ge P_{\omega,u_0}(\tau\lt\infty)\phi(\rho)$ by the martingale convergence theorem, and transience | [`Env.hitRoot_mul_le_of_harmonic`](../RWRETrees/Walk/Martingale.lean), [`Env.isTransient_of_bddAbove_lyapunov`](../RWRETrees/Walk/Lyapunov.lean) |
| The flow $\widetilde\theta(u,v)$ defined by the hitting probabilities, and its Lyapunov function | [`Env.IsTransient.exists_flow`](../RWRETrees/Walk/Lyapunov.lean) |
| **[Proposition 2.2](../paper/main.tex#L367)** | [`Env.isTransient_iff_exists_flow`](../RWRETrees/Walk/Lyapunov.lean), and [`Env.HasConductance.isTransient_iff_exists_flow`](../RWRETrees/Walk/Lyapunov.lean) for given conductances |

## Section 2.2 · Geometry of trees

| Manuscript | Lean |
| --- | --- |
| The metric on $\partial\mathcal T$ | [`RootedTree.Ray.dist_def`](../RWRETrees/Appendix/BoundaryMetric.lean), [`RootedTree.Ray.dist_le_max'`](../RWRETrees/Appendix/BoundaryMetric.lean) |
| $\pi$ separates the root from infinity if and only if the sets $U_e$ with $e\in\pi$ cover $\partial\mathcal T$ | [`RootedTree.separates_iff_cover`](../RWRETrees/Appendix/Hausdorff.lean) |
| (12), for $\delta\lt1$ | [`RootedTree.hausdorffPre`](../RWRETrees/Appendix/Hausdorff.lean), [`RootedTree.hausdorffPre_eq_iInf_ediam`](../RWRETrees/Appendix/Hausdorff.lean), [`RootedTree.hausdorffPre_eq_iInf_level`](../RWRETrees/Appendix/Hausdorff.lean) |
| $\dim_{\mathcal H}(\partial\mathcal T)=\mathrm{br_r}(\mathcal T)$, by (12) | [`RootedTree.hausdorffMeasure_eq_zero`](../RWRETrees/Appendix/Hausdorff.lean), [`RootedTree.minCut_le_hausdorffMeasure`](../RWRETrees/Appendix/Hausdorff.lean), [`RootedTree.dimH_eq_brr`](../RWRETrees/Appendix/Hausdorff.lean) |
| The measure $\mu_\theta$ on $\partial\mathcal T$ with $\mu_\theta(U_e)=\theta(e)$ | [`RootedTree.exists_boundaryMeasure`](../RWRETrees/Tree/BoundaryMeasure.lean) |
| (13) and (14), and **[Proposition 2.3](../paper/main.tex#L433)** | [`RootedTree.Flow.inv_le_energy`](../RWRETrees/Tree/BoundaryMeasure.lean), [`RootedTree.Flow.le_energy`](../RWRETrees/Tree/BoundaryMeasure.lean) |
| (16), by Fubini's theorem | [`RootedTree.Flow.lintegral_tsum_through`](../RWRETrees/Tree/BoundaryMeasure.lean) |
| (17), and **[Proposition 2.4](../paper/main.tex#L465)** | [`RootedTree.le_brr_of_bddAbove`](../RWRETrees/Tree/BoundaryMeasure.lean) |
| **[Proposition 2.5](../paper/main.tex#L493)**, by the max-flow min-cut theorem | [`RootedTree.brr_eq_iSup_flow`](../RWRETrees/Tree/Growth.lean) |

## Section 2.3 · Conditioned random walks

| Manuscript | Lean |
| --- | --- |
| $\tau_W$ and $h_\omega^W$ | [`hitTime`](../RWRETrees/Walk/Environment.lean), [`Env.hit`](../RWRETrees/Walk/Environment.lean), [`Env.hit_eq_sum`](../RWRETrees/Walk/Environment.lean) |
| The Doob transform (18) | [`Env.doob`](../RWRETrees/Walk/DoobTransform.lean) |
| **[Proposition 2.6](../paper/main.tex#L529)**, first for the paths which reach $W$ at time $n$ | [`Env.law_cyl_eq_doob`](../RWRETrees/Walk/DoobTransform.lean), [`Env.law_inter_hitTime_eq`](../RWRETrees/Walk/DoobTransform.lean), [`Env.cond_law_eq_doob_law`](../RWRETrees/Walk/DoobTransform.lean) |
| $E_{\omega,v}[\tau\mid\tau\lt\infty]=E_{\widetilde\omega,v}[\tau]$, and the comparison with the expectations of $\tau^+$ | [`Env.lintegral_hitTime_cond_eq`](../RWRETrees/Walk/DoobTransform.lean), [`Env.lintegral_returnTime_lt_top_iff`](../RWRETrees/Walk/DoobTransform.lean) |
| The conductances $c_{\widetilde\omega}(e)$ | [`Env.cond_doobRoot`](../RWRETrees/Walk/DoobTransform.lean) |
| Positive recurrence if and only if $\sum_ec(e)\lt\infty$, Proposition 9-131 of Kemeny, Snell and Knapp | [`Env.HasConductance.isPositiveRecurrent_iff`](../RWRETrees/Walk/ReturnTime.lean), [`Env.IsRecurrent.meanReturn_root_lt_top_iff`](../RWRETrees/Walk/DoobTransform.lean) |
| **[Proposition 2.7](../paper/main.tex#L536)** | [`Env.isStronglyTransient_iff`](../RWRETrees/Walk/DoobTransform.lean) |

## Section 3 · Quasi-independent percolation

| Manuscript | Lean |
| --- | --- |
| The cluster $\mathcal K_\rho$, and $\rho\leftrightarrow x$ | [`RootedTree.cluster`](../RWRETrees/Tree/Subtree.lean), [`Percolation.conn`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.connProb`](../RWRETrees/Percolation/SecondMoment.lean) |
| [Definition 2](../paper/main.tex#L558) | [`Percolation.IsQuasiIndependent`](../RWRETrees/Percolation/SecondMoment.lean) |
| Adapted conductances $\widehat c(e)\in[0,\infty]$, and $1/\widehat c(e)$ | [`Percolation.adaptedCond`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.inv_adaptedCond`](../RWRETrees/Percolation/SecondMoment.lean) |
| **[Lemma 3.1](../paper/main.tex#L569)**, by the second moment method | [`Percolation.inv_connProb_eq`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.le_measure_reach`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.measure_infinite_cluster_pos_of_flow`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.measure_infinite_cluster_pos`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.measure_infinite_cluster_pos_of_isTransient`](../RWRETrees/Percolation/SecondMoment.lean) |
| The second condition in [Proposition 3.2](../paper/main.tex#L577) | [`Percolation.HasIndependentOpenings`](../RWRETrees/Percolation/QuasiIndependent.lean) |
| $\mathbf Q_p(\rho\leftrightarrow x)$ as a product over the path to $x$ | [`Percolation.HasIndependentOpenings.connProb_eq`](../RWRETrees/Percolation/QuasiIndependent.lean) |
| The lower bound for the opening probabilities, and the quasi-independence | [`Percolation.exists_lower_bound`](../RWRETrees/Percolation/QuasiIndependent.lean), [`Percolation.isQuasiIndependent`](../RWRETrees/Percolation/QuasiIndependent.lean) |
| **Part (a)**: the union bound over a cutset | [`Percolation.measure_infinite_cluster_le`](../RWRETrees/Percolation/BranchingNumber.lean), [`Percolation.ae_finite_cluster`](../RWRETrees/Percolation/BranchingNumber.lean) |
| **Part (b)**, first claim: the flow with $\theta(e)\le(p-2\varepsilon)^{\lvert e\rvert}$ and the adapted conductances | [`Percolation.measure_infinite_cluster_pos_of_lt`](../RWRETrees/Percolation/BranchingNumber.lean) |
| The i.i.d. percolation with the parameter $p'$ on $\mathcal K_\rho$ | [`Percolation.bernoulli`](../RWRETrees/Percolation/BranchingNumber.lean), [`Percolation.hasIndependentOpenings_bernoulli`](../RWRETrees/Percolation/BranchingNumber.lean) |
| **Part (b)**, second claim: (20) contradicts part (a), applied to this second percolation | [`Percolation.exists_event_subtree`](../RWRETrees/Percolation/BranchingNumber.lean), [`Percolation.measure_exists_subtree_pos`](../RWRETrees/Percolation/BranchingNumber.lean) |

## Section 4.1 · Functional large deviation bounds

| Manuscript | Lean |
| --- | --- |
| $\psi_j$ in (21), $S_k$ and $W_{N,n}$ in (22) | [`psi`](../RWRETrees/LargeDeviation/Functional.lean), [`walkSum`](../RWRETrees/LargeDeviation/Functional.lean), [`rescaled`](../RWRETrees/LargeDeviation/Functional.lean) |
| Doob's maximal inequality for $(M_k)$ | [`martingale_prod`](../RWRETrees/LargeDeviation/Maximal.lean), [`measure_exists_le_prod_le`](../RWRETrees/LargeDeviation/Maximal.lean) |
| **[Proposition 4.1](../paper/main.tex#L646)** | [`measure_sup_rescaled_le`](../RWRETrees/LargeDeviation/Functional.lean) |
| The measure $\mathbb P_{N,n,\lambda}$, under which the $Y_j$ are independent | [`productTilt`](../RWRETrees/LargeDeviation/ChangeOfMeasure.lean), [`iIndepFun_productTilt`](../RWRETrees/LargeDeviation/ChangeOfMeasure.lean) |
| The means and the variances under $\mathbb P_{N,n,\lambda}$ | [`deriv_psi`](../RWRETrees/LargeDeviation/Functional.lean), [`deriv_deriv_psi`](../RWRETrees/LargeDeviation/Functional.lean), [`le_measure_partial_sums`](../RWRETrees/LargeDeviation/Functional.lean) |
| Doob's inequality for the martingale $(M_k)$ under $\mathbb P_{N,n,\lambda}$ | [`measure_exists_le_abs_sum_le`](../RWRETrees/LargeDeviation/Maximal.lean) |
| Chebyshev's inequality and the change of measure | [`le_measure_partial_sums`](../RWRETrees/LargeDeviation/Functional.lean), [`exists_le_measure_partial_sums`](../RWRETrees/LargeDeviation/Functional.lean) |
| **[Proposition 4.2](../paper/main.tex#L665)** | [`le_measure_sup_rescaled`](../RWRETrees/LargeDeviation/Functional.lean) |
| The function $I$ in (25) | [`rate`](../RWRETrees/LargeDeviation/RateFunction.lean) |
| (26) | [`BoundedPsi`](../RWRETrees/LargeDeviation/Convexity.lean) |
| Uniform bounds for $\psi_j$ and $\psi_j'$ by convexity, and (29) | [`exists_uniform_bound`](../RWRETrees/LargeDeviation/Convexity.lean), [`iteratedDeriv_two_cgf_le`](../RWRETrees/LargeDeviation/Convexity.lean) |
| $0\le I(v)\le C+\lvert v\rvert$, and $I$ is convex | [`BoundedPsi.rate_nonneg`](../RWRETrees/LargeDeviation/RateFunction.lean), [`BoundedPsi.exists_rate_le`](../RWRETrees/LargeDeviation/RateFunction.lean), [`BoundedPsi.convexOn_rate`](../RWRETrees/LargeDeviation/RateFunction.lean) |
| $\psi_j\ge\liminf_k\psi_k-\eta/2$ on $[\delta,1-\delta]$, and the choice of $\lambda$ in (28) | [`BoundedPsi.eventually_liminf_le`](../RWRETrees/LargeDeviation/RateFunction.lean), [`exists_max_tilt`](../RWRETrees/LargeDeviation/RateFunction.lean), [`BoundedPsi.exists_tilt`](../RWRETrees/LargeDeviation/RateFunction.lean) |
| (30), by Jensen's inequality | [`mul_le_integral_of_convexOn`](../RWRETrees/LargeDeviation/PathBound.lean) |
| The function $g$, the number $b=\inf_t(g(t)-\gamma(t))$, and the bound (27) for $N\ge J$ | [`BoundedPsi.exists_path_bound`](../RWRETrees/LargeDeviation/PathBound.lean), [`BoundedPsi.exists_path_laplace`](../RWRETrees/LargeDeviation/PathBound.lean) |
| Given $U\le n^{-\varepsilon/4}$, the random variable $n^{\varepsilon/4}U$ is uniformly distributed on $(0,1)$ | [`BoundedPsi.measure_scaled_uniform`](../RWRETrees/LargeDeviation/PathBound.lean) |
| **[Theorem 4.3](../paper/main.tex#L702)**, with the case $N\lt J$ | [`BoundedPsi.path_laplace`](../RWRETrees/LargeDeviation/PathBound.lean) |
| $\kappa_n$ in (31) | [`kappa`](../RWRETrees/LargeDeviation/Kappa.lean) |
| The bound for $\mathbb P(\kappa_n\ge u)$ by Proposition 4.1 with $\gamma(t)=bt/\lambda+x$ | [`measure_kappa_gt_le`](../RWRETrees/LargeDeviation/Kappa.lean) |
| Integration over $u\in(0,1]$ | [`lintegral_kappa_le_of_zero`](../RWRETrees/LargeDeviation/Kappa.lean) |
| **[Proposition 4.4](../paper/main.tex#L786)** | [`lintegral_kappa_le`](../RWRETrees/LargeDeviation/Kappa.lean) |

## Section 4.2 · Mapping to a tree with exponential growth

| Manuscript | Lean |
| --- | --- |
| The tree $\mathcal T^{n_0}$ and $\lvert\sigma\rvert_2$ | [`RootedTree.power`](../RWRETrees/Tree/Power.lean), [`RootedTree.power_level_eq`](../RWRETrees/Tree/Power.lean) |
| The cutset $\widetilde\pi$ of $\mathcal T^{n_0}$ for a cutset $\pi$ of $\mathcal T$ | [`RootedTree.powerProj`](../RWRETrees/Tree/Power.lean), [`RootedTree.minCut_power_le`](../RWRETrees/Tree/Power.lean) |
| A cutset of $\mathcal T^{n_0}$ as a cutset of $\mathcal T$ | [`RootedTree.minCut_le_power`](../RWRETrees/Tree/Power.lean) |
| **[Lemma 4.5](../paper/main.tex#L830)** | [`RootedTree.br_power`](../RWRETrees/Tree/Power.lean), and [`RootedTree.br_power_restrict`](../RWRETrees/Tree/Power.lean) for the subtrees of $\mathcal T$ |

## Section 4.3 · Theorem 1.1, recurrence

[Statement](../paper/main.tex#L173) · [Proof](../paper/main.tex#L856)

| Manuscript | Lean |
| --- | --- |
| $\overline\varphi(x)\le x\overline\varphi(1)$ by Hölder's inequality | [`upperPhi_le_mul`](../RWRETrees/RandomEnv/Exponents.lean) |
| The choice of $\lambda$ and $b$ | [`exists_exponent`](../RWRETrees/RandomEnv/Exponents.lean) |
| Changing finitely many of the vectors $\omega_v$ | [`Env.replaceOn`](../RWRETrees/RandomEnv/Basic.lean), [`Env.exists_cond_le`](../RWRETrees/RandomEnv/Basic.lean), [`Env.isTransient_iff_of_finite`](../RWRETrees/RandomEnv/Basic.lean) |
| $\kappa(e)$ | [`Env.pathKappa`](../RWRETrees/Main/Recurrence.lean) |
| The bound for $\mathbb E[e^{\lambda(S_k-Y_1)}]$ | [`RootedTree.exists_prod_le`](../RWRETrees/Main/Recurrence.lean) |
| $\mathbb E[\kappa(e)]\le C\lvert e\rvert^{b-\lambda}$ by Proposition 4.4 | [`exists_lintegral_kappa_le`](../RWRETrees/Main/Recurrence.lean) |
| (34), by a sequence of cutsets and Fatou's lemma | [`ae_isRecurrent_of_moments`](../RWRETrees/Main/Recurrence.lean) |
| $\sum_{\lvert e\rvert\le n}\theta(e)^2/c_\omega(e)\le\sup f_{\omega,\theta}$ by the node law | [`RootedTree.sum_energy_eq`](../RWRETrees/Main/Recurrence.lean), [`RootedTree.tsum_energy_le`](../RWRETrees/Main/Recurrence.lean) |
| Recurrence by Propositions 2.2 and 2.3 | [`Env.isRecurrent_of_minCut_eq_zero`](../RWRETrees/Main/Recurrence.lean) |
| **Theorem 1.1**, first part | [`IsRandomEnv.ae_isRecurrent`](../RWRETrees/Main/Recurrence.lean) |

## Section 4.4 · Lemma 4.6 and Theorem 1.1, transience

[Lemma 4.6](../paper/main.tex#L889) · [Proof of transience](../paper/main.tex#L914)

| Manuscript | Lean |
| --- | --- |
| The event in (36) | [`Env.BlockCond`](../RWRETrees/RandomEnv/Block.lean), [`blockEvent`](../RWRETrees/RandomEnv/Block.lean) |
| The pairs $\lbrace u,v\rbrace$ with disjoint intervals $(N,Nn_0]$, and the edges $e_j$ | [`exists_edge_sequence`](../RWRETrees/RandomEnv/Block.lean) |
| $Y_j=\log A_{e_j}$ satisfies (26), and $I(1)\le\underline q$ | [`IsRandomEnv.boundedPsi_and_rate_le`](../RWRETrees/RandomEnv/Block.lean) |
| (37) | [`log_cond_div_cond`](../RWRETrees/RandomEnv/Block.lean), [`sum_inv_le_log`](../RWRETrees/LargeDeviation/PathBound.lean) |
| **Lemma 4.6**, by Theorem 4.3 with $\gamma(t)=t$ | [`IsRandomEnv.block_lower_of_uniform`](../RWRETrees/RandomEnv/Block.lean), [`IsRandomEnv.block_lower`](../RWRETrees/RandomEnv/Block.lean) |
| The percolation on $\mathcal T^{n_0}$ | [`Env.openEdges`](../RWRETrees/Main/Transience.lean) |
| $\mathbb P(\sigma\text{ is open})\gt0$ | [`openProb_pos`](../RWRETrees/Main/Transience.lean) |
| The opening events for edges with distinct parents are independent | [`IsRandomEnv.hasIndependentOpenings`](../RWRETrees/Main/Transience.lean) |
| $\mathrm{br}(\mathcal K_\rho)\gt n_0^\varepsilon$ with positive probability, by Lemma 4.6 and Proposition 3.2(b) | [`IsRandomEnv.ae_isTransient_of_pos`](../RWRETrees/Main/Transience.lean) |
| The tree $\mathcal T^\ast$, and $\mathrm{br_r}(\mathcal T^\ast)\gt\varepsilon$ by Lemma 4.5 | [`RootedTree.spanned`](../RWRETrees/Main/Transience.lean), [`RootedTree.lt_brr_spanned`](../RWRETrees/Main/Transience.lean) |
| (39) | [`RootedTree.minCut_spanned_pos`](../RWRETrees/Main/Transience.lean) |
| The bound for $U_u$ if $e\in E^\ast$ | [`Env.le_of_mem_spanned`](../RWRETrees/Main/Transience.lean) |
| $\mathbb P(e\in E^\ast\mid\omega)\le C_\omega c_\omega(e)/\lvert e\rvert$ | [`Env.rootConst`](../RWRETrees/Main/Transience.lean), [`Env.measure_mem_spanned_le`](../RWRETrees/Main/Transience.lean) |
| The expectation of the infimum in (39), given $\omega$ | [`Env.isTransient_of_measure_ne_zero`](../RWRETrees/Main/Transience.lean) |
| The flow $\theta^\ast$ by the max-flow min-cut theorem, and its Lyapunov function | [`Env.isTransient_of_minCut_pos`](../RWRETrees/Main/Transience.lean) |
| Kolmogorov's zero-one law | [`IsRandomEnv.measure_isTransient_eq`](../RWRETrees/RandomEnv/Basic.lean), [`IsRandomEnv.ae_isTransient_or`](../RWRETrees/RandomEnv/Basic.lean) |
| **Theorem 1.1**, second part | [`IsRandomEnv.ae_isTransient_of_pos`](../RWRETrees/Main/Transience.lean), [`IsRandomEnv.ae_isTransient`](../RWRETrees/Main/Criterion.lean) |
| **Theorem 1.1** and **[Corollary 1.2](../paper/main.tex#L181)** | [`IsRandomEnv.criterion`](../RWRETrees/Main/Criterion.lean), [`IsRandomEnv.sharp_criterion`](../RWRETrees/Main/Criterion.lean) |

## Section 5.1 · Concentration of conductances

| Manuscript | Lean |
| --- | --- |
| [Assumption 1.3](../paper/main.tex#L208)(a)–(c), and $B_e$ | [`AsymptoticDrift`](../RWRETrees/AsymptoticDrift/Assumption.lean), [`logRatio`](../RWRETrees/AsymptoticDrift/Assumption.lean) |
| $\mathbb E[\cosh(\delta(B_\sigma-\mathbb E[B_\sigma]))]\lt\infty$ | [`integrable_cosh_of_moments`](../RWRETrees/AsymptoticDrift/ExpMoment.lean) |
| (40) and (41) | [`exp_moment_bounds`](../RWRETrees/AsymptoticDrift/ExpMoment.lean), [`AsymptoticDrift.exists_exp_moment_bounds`](../RWRETrees/AsymptoticDrift/Assumption.lean) |
| (42), by Markov's inequality | [`AsymptoticDrift.exists_tail_bound`](../RWRETrees/AsymptoticDrift/Concentration.lean) |
| (45), for the sum over the edges $\sigma\le e$ with $\lvert\sigma\rvert\gt m$ | [`AsymptoticDrift.exists_mean_bound`](../RWRETrees/AsymptoticDrift/Concentration.lean) |
| **[Proposition 5.1](../paper/main.tex#L982)**, with (43) by the Borel–Cantelli lemma and (44) | [`AsymptoticDrift.ae_cond_bounds`](../RWRETrees/AsymptoticDrift/Concentration.lean) |

## Section 5.2 · Hitting probabilities

[Lemma 5.2](../paper/main.tex#L1032) · [Proof](../paper/main.tex#L1039)

| Manuscript | Lean |
| --- | --- |
| $\mathcal T_\infty$, $v_\ast$, $d_k^-$ and $d_k^+$ | [`RootedTree.core`](../RWRETrees/Tree/Core.lean), [`RootedTree.core_eq_compl_iUnion_removed`](../RWRETrees/Tree/Core.lean), [`RootedTree.coreAnc`](../RWRETrees/Tree/Core.lean), [`RootedTree.minChildren`](../RWRETrees/Tree/Core.lean), [`RootedTree.maxChildren`](../RWRETrees/Tree/Core.lean) |
| (6) and (7), and Assumption 1.3(d) | [`HasRegularCore`](../RWRETrees/Main/PhaseTransition.lean), [`HasSmallCoreVariance`](../RWRETrees/AsymptoticDrift/Resistance.lean) |
| The edges of $\mathcal T_\infty$ at level $n$, and the flow which splits equally | [`RootedTree.card_coreLevel_le`](../RWRETrees/Tree/Core.lean), [`RootedTree.coreFlow`](../RWRETrees/Tree/Core.lean), [`RootedTree.coreFlow_le`](../RWRETrees/Tree/Core.lean) |
| The common limit in (6) is $\mathrm{br_r}(\mathcal T)$ | [`RootedTree.brr_eq_of_tendsto`](../RWRETrees/Tree/Core.lean) |
| $R_k(t)$ in (47) | [`resistance`](../RWRETrees/AsymptoticDrift/Resistance.lean), [`HasExpBound.isResistance`](../RWRETrees/AsymptoticDrift/Resistance.lean) |
| (48) | [`log_childFactor_mem`](../RWRETrees/AsymptoticDrift/Resistance.lean), [`HasExpBound.mom_ratio`](../RWRETrees/AsymptoticDrift/Resistance.lean), [`HasExpBound.tendsto_log_resistance`](../RWRETrees/AsymptoticDrift/Resistance.lean) |
| $h_{\omega,N}(v)$ | [`hitN`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| (50), by Jensen's inequality | [`mom_sum_le`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| (52), by the strong Markov property, and $h_{\omega,N}(u^{-1})\gt h_{\omega,N}(u)$ | [`Env.hit_eq_mul`](../RWRETrees/Walk/Lyapunov.lean), [`Env.hit_eq_div`](../RWRETrees/Walk/CoreHitting.lean), [`Env.hit_coreSet_lt_parent`](../RWRETrees/Walk/CoreHitting.lean) |
| (53) and (54) | [`hitN_telescope`](../RWRETrees/AsymptoticDrift/HittingMoments.lean), [`mom_path_le`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| The ratios of hitting probabilities depend on the transition vectors in disjoint sets of vertices | [`measurable_hit_of_isAnc`](../RWRETrees/AsymptoticDrift/HittingMoments.lean), [`IsRandomEnv.mom_mul_eq`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| (55) | [`mom_child_le`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| Excursions into finite subtrees return almost surely | [`Env.hit_coreSet_eq_of_notMem_core`](../RWRETrees/Walk/CoreHitting.lean) |
| (56) | [`Env.hit_parent_sub_eq`](../RWRETrees/Walk/CoreHitting.lean) |
| (51), by backward induction on the level | [`mom_diff_le_of_isAnc`](../RWRETrees/AsymptoticDrift/HittingMoments.lean), [`IsRandomEnv.mom_diff_le`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| (49) | [`IsRandomEnv.mom_ratio_le`](../RWRETrees/AsymptoticDrift/HittingMoments.lean) |
| $h_{\omega,N}(v)\to h_\omega(v)$ as $N\to\infty$, and Fatou's lemma | [`Env.tendsto_hit_coreSet`](../RWRETrees/Walk/CoreHitting.lean), [`IsRandomEnv.mom_hitRoot_le`](../RWRETrees/AsymptoticDrift/HittingOrder.lean) |
| (57), by Lemma C.1 | [`tendsto_log_tail`](../RWRETrees/AsymptoticDrift/Resistance.lean) |
| Markov's inequality for both values of $t$, and the Borel–Cantelli lemma | [`HasExpBound.measure_hitRoot_le`](../RWRETrees/AsymptoticDrift/HittingOrder.lean), [`AsymptoticDrift.ae_hitRoot_core`](../RWRETrees/AsymptoticDrift/HittingOrder.lean) |
| $h_\omega(v)=h_\omega(v_\ast)$ | [`Env.hitRoot_coreAnc`](../RWRETrees/Walk/CoreHitting.lean) |
| **Lemma 5.2** | [`AsymptoticDrift.ae_hitRoot`](../RWRETrees/AsymptoticDrift/HittingOrder.lean), and [`AsymptoticDrift.ae_tendsto_hitRoot`](../RWRETrees/Main/PhaseTransition.lean) in the form (46) |

## Sections 5.3 to 5.5 · Theorem 1.4

[Statement](../paper/main.tex#L225) · [Section 5.3](../paper/main.tex#L1197) · [Section 5.4](../paper/main.tex#L1222) · [Section 5.5](../paper/main.tex#L1235)

| Manuscript | Lean |
| --- | --- |
| A unit flow with $\theta(e)\le C\lvert e\rvert^{-s}$ for $s\lt\mathrm{br_r}(\mathcal T)$, by Proposition 2.5 or along a ray | [`RootedTree.exists_isUnit_flow_le`](../RWRETrees/AsymptoticDrift/Criteria.lean) |
| **Transience** for $\alpha\lt\mathrm{br_r}(\mathcal T)-1$ | [`Env.isTransient_of_le_cond`](../RWRETrees/AsymptoticDrift/Criteria.lean), [`AsymptoticDrift.ae_isTransient`](../RWRETrees/Main/PhaseTransition.lean) |
| **Recurrence** for $\alpha\gt\mathrm{br_r}(\mathcal T)-1$, by Proposition 2.4 | [`Env.isRecurrent_of_cond_le`](../RWRETrees/AsymptoticDrift/Criteria.lean), [`AsymptoticDrift.ae_isRecurrent`](../RWRETrees/Main/PhaseTransition.lean) |
| Comparison of $\sum_ec_\omega(e)$ with the Dirichlet series $\mathcal M(s)$ | [`RootedTree.summable_edge_of_le`](../RWRETrees/AsymptoticDrift/Criteria.lean), [`RootedTree.not_summable_edge_of_le`](../RWRETrees/AsymptoticDrift/Criteria.lean) |
| **Positive recurrence** and **null recurrence**, by Proposition 9-131 of Kemeny, Snell and Knapp | [`Env.HasConductance.isPositiveRecurrent_iff`](../RWRETrees/Walk/ReturnTime.lean), [`AsymptoticDrift.ae_isPositiveRecurrent`](../RWRETrees/Main/PhaseTransition.lean), [`AsymptoticDrift.ae_isNullRecurrent`](../RWRETrees/Main/PhaseTransition.lean) |
| **Theorem 1.4(a)** | [`AsymptoticDrift.recurrence_transience`](../RWRETrees/Main/PhaseTransition.lean) |
| The bounds for the terms of the sum in (58), with $4\varepsilon$ in place of $3\varepsilon$ | [`AsymptoticDrift.ae_series_bounds`](../RWRETrees/Main/PhaseTransition.lean) |
| **Strong transience** and **weak transience** | [`AsymptoticDrift.ae_isStronglyTransient`](../RWRETrees/Main/PhaseTransition.lean), [`AsymptoticDrift.ae_isWeaklyTransient`](../RWRETrees/Main/PhaseTransition.lean) |
| **Theorem 1.4(b)** | [`AsymptoticDrift.strong_weak_transience`](../RWRETrees/Main/PhaseTransition.lean) |

## Section 6 · Edge-reinforced random walks

[Lemma 6.1](../paper/main.tex#L1262) · [Theorem 1.5](../paper/main.tex#L261) · [Proof of Theorem 1.5](../paper/main.tex#L1282)

| Manuscript | Lean |
| --- | --- |
| $\Xi_n(e)$, and the transition law (8) | [`traversals`](../RWRETrees/Reinforced/Crossings.lean), [`errwProb`](../RWRETrees/Reinforced/EdgeReinforced.lean), [`IsERRW`](../RWRETrees/Reinforced/EdgeReinforced.lean) |
| The Dirichlet random environment (59) | [`dirichlet`](../RWRETrees/Distributions/Dirichlet.lean), [`IsDirichletEnv`](../RWRETrees/Reinforced/DirichletEnv.lean), [`errwParam`](../RWRETrees/Reinforced/EdgeReinforced.lean), [`exists_isDirichletEnv`](../RWRETrees/Reinforced/DirichletEnv.lean) |
| Between two visits to $x$ the walk leaves and returns along the same edge | [`stepCount_parent_eq`](../RWRETrees/Reinforced/Crossings.lean), [`traversals_eq`](../RWRETrees/Reinforced/Crossings.lean) |
| The time $\tau_n(x)$, and the vertex to which a path moves after the $n$-th visit to $x$ | [`visitTime`](../RWRETrees/Reinforced/PolyaUrn.lean), [`exitVertex`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| $U_{n-1}(x,y)=1+\delta(x)\Xi_{\tau_n(x)}(x,y)$ | [`urnWeight`](../RWRETrees/Reinforced/PolyaUrn.lean), [`urnWeight_exitVertex`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| The draws $\xi_n(x)$, which are independent given the environment | [`Env.drawLaw`](../RWRETrees/Reinforced/PolyaUrn.lean), [`urnLaw`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| The Pólya urns, and Theorem 2.4.2 of Renlund | [`IsPolyaUrn`](../RWRETrees/Reinforced/PolyaUrn.lean), [`IsDirichletEnv.isPolyaUrn`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| The urns at distinct vertices are independent | [`IsRandomEnv.iIndepFun_draws`](../RWRETrees/Reinforced/PolyaUrn.lean), [`IsRandomEnv.urnLaw_forall_eq_prod`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| The walk that is driven by the urns has the transition law (8), and it is a random walk in the Dirichlet environment | [`urnWalk`](../RWRETrees/Reinforced/PolyaUrn.lean), [`IsDirichletEnv.map_urnWalk_cyl_succ`](../RWRETrees/Reinforced/PolyaUrn.lean), [`map_urnWalk_urnLaw`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| **Lemma 6.1** | [`IsERRW.map_eq_annealedLaw`](../RWRETrees/Reinforced/PolyaUrn.lean) |
| The moments of the ratio of two components of a Dirichlet vector | [`lintegral_dirichlet_div_rpow`](../RWRETrees/Distributions/Dirichlet.lean), [`IsDirichletEnv.edgeMoment_eq`](../RWRETrees/Reinforced/DirichletEnv.lean) |
| Stirling's approximation, 6.1.41 of Abramowitz and Stegun, and $\log\mathbb E[A_e^x]=S_1+S_2+O(\delta(v)^3)$ | [`abs_stirlingError_le`](../RWRETrees/Appendix/Stirling.lean), [`isBigO_errwLog_sub`](../RWRETrees/Main/EdgeReinforced.lean) |
| The terms $S_1=x(2x-1)\delta(v)+O(\delta(v)^2)$ and $S_2=O(\delta(v)^3)$ | [`errwS₁_eq`](../RWRETrees/Main/EdgeReinforced.lean), [`isBigO_errwS₁_sub`](../RWRETrees/Main/EdgeReinforced.lean), [`isBigO_errwS₂`](../RWRETrees/Main/EdgeReinforced.lean) |
| $\log\mathbb E[A_e^x]=x(2x-1)\delta(v)+O(\delta(v)^2)$ | [`isBigO_errwLog`](../RWRETrees/Main/EdgeReinforced.lean) |
| $\lvert e\rvert\log\mathbb E[A_e^x]\to\varphi(x)$ | [`tendsto_delta_zero`](../RWRETrees/Main/EdgeReinforced.lean), [`tendsto_edgeLog_errw`](../RWRETrees/Main/EdgeReinforced.lean) |
| $\sup_x(x-\varphi(x))=q_\beta$ | [`iSup_sub_eq_errwThreshold`](../RWRETrees/Main/EdgeReinforced.lean) |
| **Theorem 1.5**, by Corollary 1.2 | [`IsERRW.recurrence_transience`](../RWRETrees/Main/EdgeReinforced.lean) |

## Section 7 · Vertex-reinforced jump processes

[Lemma 7.1](../paper/main.tex#L1353) · [Lemma 7.2](../paper/main.tex#L1390) · [Theorem 1.6](../paper/main.tex#L280) · [Proof of Theorem 1.6](../paper/main.tex#L1393)

| Manuscript | Lean |
| --- | --- |
| The process $\mathbf Z$, given by its positions $X_n$ and its holding times $S_n$ | [`IsVRJP`](../RWRETrees/Reinforced/VertexReinforced.lean), [`vrjpWeight`](../RWRETrees/Reinforced/VertexReinforced.lean), [`exists_isVRJP`](../RWRETrees/Reinforced/VertexExistence.lean) |
| The transition law $\mathbb P(Z_{t+h}=v\mid\mathcal H_t)=L(v,t)h+o(h)$ | [`IsVRJP.abs_condProb_sub_le`](../RWRETrees/Reinforced/TransitionLaw.lean), [`IsVRJP.tendsto_condProb_div`](../RWRETrees/Reinforced/TransitionLaw.lean) |
| $\mathbb P(T_v\le t)=\ell_v\int_0^t\mathbb P(s\lt T_v\wedge\zeta, Z_s=v^{-1})\mathrm ds$ | [`IsVRJP.measure_first_visit`](../RWRETrees/Reinforced/NonExplosion.lean), [`IsVRJP.measure_visitSet_eq`](../RWRETrees/Reinforced/NonExplosion.lean) |
| $\mathbb P(T_v\le t)\le\ell_v\int_0^t\mathbb P(T_{v^{-1}}\le s)\mathrm ds$ | [`IsVRJP.measure_visitSet_le`](../RWRETrees/Reinforced/NonExplosion.lean) |
| The iterated inequality, and $\mathbb P(T_v\le t)\le Ca^{-\lvert v\rvert}$ | [`IsVRJP.measure_visitSet_le_prod`](../RWRETrees/Reinforced/NonExplosion.lean), [`exists_bound_visit`](../RWRETrees/Reinforced/NonExplosion.lean) |
| In a finite component the total jump rate is bounded | [`IsVRJP.measure_stay_eq_zero`](../RWRETrees/Reinforced/NonExplosion.lean) |
| **Lemma 7.1** | [`IsVRJP.nonexplosive`](../RWRETrees/Reinforced/NonExplosion.lean) |
| $D(t)$, both formulas | [`clock`](../RWRETrees/Reinforced/Clock.lean), [`IsJumpPath.clock_eq`](../RWRETrees/Reinforced/Clock.lean), [`IsJumpPath.clock_eq_integral`](../RWRETrees/Reinforced/Clock.lean) |
| The process $\widetilde Z_t=Z_{D^{-1}(t)}$ | [`timeChange`](../RWRETrees/Reinforced/TimeChange.lean), [`IsJumpPath.jumpTime_le_clock`](../RWRETrees/Reinforced/Clock.lean), [`IsJumpPath.clock_lt_jumpTime`](../RWRETrees/Reinforced/Clock.lean), [`IsJumpPath.jumpPath_timeChange_eq_some_iff`](../RWRETrees/Reinforced/Clock.lean) |
| The inverse Gaussian distribution, and (60) by formula 9.6.24 of Abramowitz and Stegun | [`invGaussian`](../RWRETrees/Distributions/InverseGaussian.lean), [`besselK`](../RWRETrees/Appendix/BesselK.lean), [`integral_invGaussian_rpow`](../RWRETrees/Distributions/InverseGaussian.lean) |
| The mixture $\Upsilon$ of Markov jump processes | [`IsMixedJumpProcess`](../RWRETrees/Reinforced/MixtureLaw.lean), [`exists_isMixedJumpProcess`](../RWRETrees/Reinforced/VertexExistence.lean) |
| The densities of the holding times of $\widetilde Z$ and of $\Upsilon$ along a path | [`lmarginal_timeChange`](../RWRETrees/Reinforced/TimeChange.lean), [`newDensity_eq`](../RWRETrees/Reinforced/Mixture.lean), [`mixDensity_eq`](../RWRETrees/Reinforced/Mixture.lean), [`lintegral_mixDensity`](../RWRETrees/Reinforced/Mixture.lean) |
| **Lemma 7.2**, Theorem 3 of Chen and Zeng | [`IsVRJP.map_timeChange_eq`](../RWRETrees/Reinforced/MixtureLaw.lean), and [`IsVRJP.finiteDim_eq`](../RWRETrees/Reinforced/VertexExistence.lean) for the processes in continuous time |
| The transition probabilities $\omega_{v,u}$ of the discrete-time process, and the ratio $\omega_{v^{-1},v}/\omega_{v^{-1},v^{-2}}$ | [`rateEnv`](../RWRETrees/Reinforced/JumpChain.lean), [`ratio_rateEnv`](../RWRETrees/Reinforced/JumpChain.lean) |
| The conductances (61), up to a common factor | [`vrjpCond`](../RWRETrees/Reinforced/JumpChain.lean), [`exists_cond_rateEnv_eq`](../RWRETrees/Reinforced/JumpChain.lean), [`hasConductance_rateEnv`](../RWRETrees/Reinforced/JumpChain.lean) |
| The discrete-time process is a random walk with these conductances, by Lemma 7.2 | [`IsMixedJumpProcess.map_pos_eq_annealedLaw`](../RWRETrees/Reinforced/JumpChain.lean), [`IsVRJP.map_pos_eq_annealedLaw`](../RWRETrees/Reinforced/JumpChain.lean) |
| (62) | [`tendsto_weight_div_level`](../RWRETrees/Main/VertexReinforced.lean) |
| The two comparison walks, (63) and (64) | [`truncEnv`](../RWRETrees/Reinforced/ComparisonWalks.lean), [`exists_cond_bounds`](../RWRETrees/Main/VertexReinforced.lean), [`isRandomEnv_truncEnv`](../RWRETrees/Reinforced/ComparisonWalks.lean), [`ratio_truncEnv`](../RWRETrees/Reinforced/ComparisonWalks.lean) |
| The expansion 9.7.2 of the Bessel function in Abramowitz and Stegun | [`exists_besselK_expansion`](../RWRETrees/Appendix/BesselK.lean) |
| (65) | [`exists_integral_rpow`](../RWRETrees/Distributions/InverseGaussian.lean) |
| $\mathbb E[\Lambda_v^x(\Lambda_v-1)^4]=O((\ell_v\ell_{v^{-1}})^{-2})$ | [`exists_integral_rpow_mul_pow_four`](../RWRETrees/Distributions/TruncatedMoments.lean) |
| The bound for the change of $y^{2x}$ by the truncation, and the moments of $A_e^{(i)}$ | [`IsTruncation.abs_rpow_sub_le`](../RWRETrees/Distributions/TruncatedMoments.lean), [`IsTruncation.exists_integral`](../RWRETrees/Distributions/TruncatedMoments.lean), [`edgeMoment_truncEnv`](../RWRETrees/Reinforced/ComparisonWalks.lean) |
| $\log\mathbb E[(A_e^{(i)})^x]=x/\lvert e\rvert+x(2x-1)/(\ell_v\ell_{v^{-1}})+O(\lvert e\rvert^{-2})$ | [`isBigO_log_edgeMoment_truncEnv`](../RWRETrees/Main/VertexReinforced.lean) |
| $\lvert e\rvert\log\mathbb E[(A_e^{(i)})^x]\to\varphi(x)$ | [`tendsto_edgeLog_truncEnv`](../RWRETrees/Main/VertexReinforced.lean) |
| $\sup_x(x-\varphi(x))=1/(8\gamma^2)$ | [`iSup_sub_eq_vrjp`](../RWRETrees/Main/VertexReinforced.lean) |
| Comparison of the conductances by Proposition 2.2 | [`Env.IsTransient.of_le`](../RWRETrees/Walk/Lyapunov.lean) |
| **Theorem 1.6**, by Corollary 1.2 | [`IsVRJP.recurrence_transience_pos`](../RWRETrees/Main/VertexReinforced.lean), [`IsVRJP.recurrence_transience`](../RWRETrees/Main/VertexReinforced.lean) |

## Appendices A, B and C

| Manuscript | Lean |
| --- | --- |
| **[Lemma A.1](../paper/main.tex#L1468)**, Theorem 7 of Hardy and Riesz, by summation by parts | [`abscissa`](../RWRETrees/Appendix/DirichletSeries.lean), [`dirichletConverges_of_bound`](../RWRETrees/Appendix/DirichletSeries.lean), [`dirichletConverges_of_abscissa_lt`](../RWRETrees/Appendix/DirichletSeries.lean), [`not_dirichletConverges_of_lt_abscissa`](../RWRETrees/Appendix/DirichletSeries.lean) |
| $N_{1/n}(\partial\mathcal T)=M_n$ | [`RootedTree.coverNumber_eq`](../RWRETrees/Appendix/Minkowski.lean) |
| $(M_n)$ is nondecreasing, and $\limsup_n\log M_n/\log n=\mathrm{gr_p}(\mathcal T)$ | [`RootedTree.levelCard_mono`](../RWRETrees/Appendix/Minkowski.lean), [`RootedTree.grp_le_limsup_of_no_leaves`](../RWRETrees/Appendix/Minkowski.lean), [`RootedTree.limsup_log_levelCard_eq`](../RWRETrees/Appendix/Minkowski.lean) |
| **[Proposition B.1](../paper/main.tex#L1478)** | [`RootedTree.upperMinkowskiDim_eq_grp`](../RWRETrees/Appendix/Minkowski.lean) |
| **[Lemma B.2](../paper/main.tex#L1527)** | [`RootedTree.brr_le_liminf`](../RWRETrees/Tree/Growth.lean), [`RootedTree.liminf_le_grp`](../RWRETrees/Tree/Growth.lean), [`RootedTree.grp_le_limsup`](../RWRETrees/Tree/Growth.lean) |
| $\sum_{n\ge1}(x+n)^{-s}\le\int_0^\infty(x+t)^{-s}\mathrm dt\le\sum_{n\ge0}(x+n)^{-s}$ | [`tsum_add_rpow_neg_le`](../RWRETrees/Appendix/ZetaSum.lean), [`le_tsum_add_rpow_neg`](../RWRETrees/Appendix/ZetaSum.lean) |
| **[Lemma C.1](../paper/main.tex#L1549)** | [`isEquivalent_tsum_add_rpow_neg`](../RWRETrees/Appendix/ZetaSum.lean) |

## Differences from the manuscript

### Results that the manuscript cites

No result from the literature is assumed. Mathlib contains Doob's maximal inequality, the martingale convergence theorem, the Borel–Cantelli lemma, Kolmogorov's zero-one law and the basic properties of tilted measures. The following results are proved in the library.

* **The max-flow min-cut theorem** ([Proposition 2.5](../paper/main.tex#L493), [Proposition 3.2(b)](../paper/main.tex#L590) and the end of [Section 4.4](../paper/main.tex#L914)). For an edge $e$ and $k\ge0$ let $F_k(e)$ be the smallest weight of a set of edges that separates $e$ from the vertices $k$ levels below $e$, where the set may contain $e$ itself. Then $F_{k+1}(e)$ is the minimum of the weight of $e$ and the sum of the numbers $F_k(\sigma)$ over the children $\sigma$ of $e$. The limits as $k\to\infty$ satisfy the same recursion, and a flow whose strength is the infimum of the weights of the cutsets is obtained by splitting at each vertex in proportion to these limits.
* **[Lemma 3.1](../paper/main.tex#L569)**, Theorem 5.19 of Lyons and Peres. Let $\theta$ be a unit flow with a bounded Lyapunov function for the adapted conductances. The second moments of $\sum_{\lvert x\rvert=N}\theta(x)\mathbf 1_{\lbrace\rho\leftrightarrow x\rbrace}/\mathbf Q(\rho\leftrightarrow x)$ are bounded in $N$, and the Cauchy–Schwarz inequality gives a lower bound for the probability that the cluster reaches the level $N$.
* **[Proposition 2.6](../paper/main.tex#L529)**, for which the manuscript refers to Lemma 4.1 of Lo, Menshikov and Wade. The probability of a given path that reaches $W$ for the first time at time $n$ is a telescoping product.
* **Proposition 9-131 of Kemeny, Snell and Knapp** ([Proposition 2.7](../paper/main.tex#L536) and [Section 5.4](../paper/main.tex#L1222)) follows from the identity $\sum_v\pi(v)P_{\omega,v}(\tau_a\lt\infty)=\pi(a)E_{\omega,a}[\tau_a^+]$ for the reversing measure $\pi(v)=\sum_{u\sim v}c(v,u)$, where $\tau_a$ and $\tau_a^+$ are the times of the first visit and of the first return to $a$ ([`Env.HasConductance.tsum_mass_mul_hit`](../RWRETrees/Walk/ReturnTime.lean)).
* **Theorem 2.4.2 of Renlund** ([Lemma 6.1](../paper/main.tex#L1262)), the representation of a Pólya urn as a mixture of independent draws. If $(\omega_i)$ has the Dirichlet distribution with the parameters $(a_i)$, then $\mathbb E[\omega_j\prod_i\omega_i^{k_i}]=\frac{a_j+k_j}{\sum_i(a_i+k_i)}\mathbb E[\prod_i\omega_i^{k_i}]$ for all integers $k_i\ge0$ ([`lintegral_dirichlet_mul`](../RWRETrees/Distributions/Dirichlet.lean)). Hence, if the draws are independent given $(\omega_i)$ with the probabilities $\omega_i$, then the conditional probabilities of the next draw, given the previous ones, are those of the urn ([`IsDirichletEnv.isPolyaUrn`](../RWRETrees/Reinforced/PolyaUrn.lean)). The formula for the moments of the ratio of two components of a Dirichlet vector ([proof of Theorem 1.5](../paper/main.tex#L1282)) is proved with the representation of this vector by independent Gamma random variables ([`lintegral_dirichlet_div_rpow`](../RWRETrees/Distributions/Dirichlet.lean)).
* **[Lemma 7.2](../paper/main.tex#L1390)**, Theorem 3 of Chen and Zeng. For a given sequence of positions, the joint density of the holding times of $\widetilde{\mathbf Z}$ is computed by a change of variables. For given values of the $\Lambda_v$ the density of the holding times of $\mathbf\Upsilon$ is a product over the edges, and the integrals over the $\Lambda_v$ are explicit. The two densities agree.
* **Formulas 6.1.41, 9.6.24 and 9.7.2 of Abramowitz and Stegun.** The function $K_\nu(z)=\int_0^\infty e^{-z\cosh t}\cosh(\nu t)\mathrm dt$ is defined by the formula 9.6.24. The expansion 9.7.2 is deduced from this definition with a bound for the error, and Stirling's approximation is proved with the bound $3/z^3$ for the error if $z\ge2$.
* **[Lemma A.1](../paper/main.tex#L1468)**, Theorem 7 of Hardy and Riesz, is proved by summation by parts.

### Details

* **Formula (12)** in [Section 2.2](../paper/main.tex#L402) is proved for $\delta\lt1$. It is not true in general for $\delta\ge1$. Then $\partial\mathcal T$ is a cover of itself, so that the left-hand side is at most $1$, while for the binary tree and $\lambda=1$ the sum over each cutset is at least $2$. The manuscript uses the formula only for $\delta\downarrow0$.
* **The measure $\mu_\theta$** in [Section 2.2](../paper/main.tex#L438) is constructed as the law of a Markov chain on the vertices that moves from $v$ to its child $w$ with probability $\theta(w)/\theta(v)$. In (13) the sum over all edges is used, not only the sum over the edges $e$ with $\lvert e\rvert\ge n$.
* **[Lemma 3.1](../paper/main.tex#L569)** is proved for adapted conductances $\widehat c(e)$ with values in $[0,\infty]$. An edge can be open almost surely, and then $\widehat c(e)$ can be infinite; this is the case for the edges at the root in the proof of transience in Theorem 1.1. The transience of the random walk with these conductances is expressed by the criterion in Proposition 2.2. In the [proof of Proposition 3.2(b)](../paper/main.tex#L590) the lemma is applied with $1/\widehat c(e)=\mathbf Q(\rho\leftrightarrow u)^{-1}-\mathbf Q(\rho\leftrightarrow u^{-1})^{-1}$ for $e=\lbrace u^{-1},u\rbrace$ ([`Percolation.inv_adaptedCond`](../RWRETrees/Percolation/SecondMoment.lean), [`Percolation.measure_infinite_cluster_pos_of_flow`](../RWRETrees/Percolation/SecondMoment.lean)).
* **The second percolation** in the [proof of Proposition 3.2(b)](../paper/main.tex#L590). The set $\mathcal K_\rho^{(p,p')}$ is the cluster of the root for the edges that are open in both percolations. The percolation with these open edges satisfies the assumptions of the first part of (b) with $pp'$ in place of $p$. That the cluster has the same distribution as $\mathcal K_\rho^{(pp')}$ is not needed.
* **[Proof of transience](../paper/main.tex#L914) in Theorem 1.1.** The environment and the random variables $U_u$ are defined on a product space, and the conditional probabilities given $\omega$ are the integrals over the second factor for a fixed $\omega$.
* **[Proposition 5.1](../paper/main.tex#L982).** Only the random variables $B_\sigma$ with $\lvert\sigma\rvert\gt m$ are centred. The sum of the others is bounded for each environment, so that their expectations, which need not exist, are not used.
* **Null sets of environments.** The numbers $\omega_{v,u}$ are positive only almost surely. In the proofs the environment is changed on a null set, so that it is positive everywhere.
* **The strong Markov property** is used in (52) for hitting probabilities. If the walk that starts at $v$ has to visit $u$ before it can reach the set $W$, then $P_{\omega,v}(\tau_W\lt\infty)=P_{\omega,v}(\tau_u\lt\infty)P_{\omega,u}(\tau_W\lt\infty)$. This identity, also for the walk that is stopped at the level $N$, is proved by conditioning on the first step and induction on the number of steps ([`Env.hit_eq_mul`](../RWRETrees/Walk/Lyapunov.lean)).
* **[Theorem 1.6](../paper/main.tex#L1393).** The process $\mathbf Z$ is defined by its positions and its holding times; see [STATEMENT.md](STATEMENT.md#readings). If this process does not explode and the random variables $Z_t$ are measurable, then it has the transition law in the manuscript. The proof of the theorem does not use this fact.
