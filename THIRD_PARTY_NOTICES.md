# Third-party licences and attribution

The licence of this repository is [LICENSE](LICENSE). The Lean files in this repository were written for it; none of them is copied or adapted from another project. They depend on Lean and on Mathlib, which are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) and are not a part of this repository.

## Related projects

We looked for code that could be used here in the following projects. Both are published under the Apache 2.0 licence.

| Project | Related content | Use |
| --- | --- | --- |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/670b86ea99533d6d4b76c10eda151b2b3bb4d0ea/PaperLib/Probability/RandomWalk/ElectricalNetwork), commit `670b86ea99533d6d4b76c10eda151b2b3bb4d0ea` | Random walks on locally finite networks: transience in terms of effective conductances and of the energy of flows. | None. The manuscript characterises transience by the Lyapunov function of a flow (Proposition 2.2), and the Lean proof follows it. The project uses a later version of Lean. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Probability/Distributions/Dirichlet), commit `1f9b4414105d86e487a4ac4c3d3397076a44d0d2` | The Dirichlet distribution as the law of a vector of independent Gamma random variables that is divided by its sum. | The same definition is used in [Dirichlet.lean](RWRETrees/Distributions/Dirichlet.lean). No code was taken. |

## Scripts

The scripts in `scripts/` and the workflows in `.github/workflows/` are adapted from [Limit-theorems-of-RW-with-spatio-temporal-drift](https://github.com/tuan-minh-nguyen/Limit-theorems-of-RW-with-spatio-temporal-drift) by Tuan-Minh Nguyen, which has the same licence.
