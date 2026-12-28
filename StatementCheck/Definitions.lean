module

public import Mathlib

/-! # The notions of the manuscript in terms of Mathlib

The statements of the manuscript are written out in the files `Theorems.lean` and `Lemmas.lean`. They
use Mathlib and the definitions in this file. These definitions follow the text of the manuscript and
are written in terms of Mathlib: this file does not import the library `RWRETrees`. The files
`Trees.lean`, `Walks.lean`, `Drift.lean`, `Flows.lean`, `Boundary.lean`, `Sums.lean` and
`Reinforced.lean` contain the proofs that the definitions have the intended properties and that they
agree with those of the library. The file `Examples.lean` contains the proofs that the processes
considered in the manuscript exist and satisfy the hypotheses of the theorems.

**Conventions.** The tree `𝒯 = (V, E)` is a graph `G : SimpleGraph V` with `G.IsTree`, with finite
degrees (`G.LocallyFinite`) and with infinitely many vertices. Its root is a vertex `ρ`. The distance
`|v|` is `G.dist ρ v`, the set `𝒩_v` of neighbours is `G.neighborFinset v`, and `E` is the set
`G.edgeSet` of the unordered pairs `s(u, v)` of adjacent vertices. As in the manuscript, an edge
`e = {v⁻¹, v}` is often described by its endpoint `v ≠ ρ`, and `|e| = |v|`. The path from the root to
`v` consists of the vertices `v, v⁻¹, v⁻², …`, which are written as `(parent G ρ)^[k] v`; hence a sum over
`e ∈ 𝒫_v` is a sum over `k < |v|`. Quantities that can be infinite take values in `[0, ∞]`, that is
`ℝ≥0∞`, or in `[-∞, ∞]`, that is `EReal`. The set `V` carries the `σ`-field of all subsets, and the
space `ℕ → V` of paths carries the product `σ`-field. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Nat

namespace StatementCheck

/-! ### The tree (Section 1.1) -/

section Tree

variable {V : Type*} (G : SimpleGraph V) (ρ : V)

/-- The vertex `u` is the parent of `v`: it is a neighbour of `v`, and it is closer to the root. -/
def IsParent (u v : V) : Prop := G.Adj u v ∧ G.dist ρ v = G.dist ρ u + 1

/-- The parent `v⁻¹` of a vertex `v ≠ ρ`. -/
noncomputable def parent (v : V) : V := @Classical.epsilon V ⟨v⟩ fun u ↦ IsParent G ρ u v

/-- The edge `{v⁻¹, v}` for a vertex `v ≠ ρ`. -/
noncomputable def edge (v : V) : Sym2 V := s(parent G ρ v, v)

/-- The distance `|e|` of an edge from the root. For `e = {v⁻¹, v}` this is `|v|`. -/
noncomputable def edgeDist (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v ↦ max (G.dist ρ u) (G.dist ρ v), fun _ _ ↦ max_comm _ _⟩

/-- The vertex `u` lies on the shortest path from the root to `v`, written `u ≤ v`. -/
def IsAncestor (u v : V) : Prop := G.dist ρ v = G.dist ρ u + G.dist u v

/-- An infinite self-avoiding path `ξ_0, ξ_1, …` that starts from the root. -/
structure IsRay (ξ : ℕ → V) : Prop where
  zero : ξ 0 = ρ
  adj : ∀ i, G.Adj (ξ i) (ξ (i + 1))
  injective : Function.Injective ξ

/-- The set `π` of edges separates the root from infinity: every infinite self-avoiding path from the
root uses an edge of `π`. -/
def Separates (π : Set (Sym2 V)) : Prop := ∀ ξ, IsRay G ρ ξ → ∃ i, s(ξ i, ξ (i + 1)) ∈ π

/-- A cutset is a minimal set of edges that separates the root from infinity. -/
def IsCutset (π : Set (Sym2 V)) : Prop := Minimal (Separates G ρ) π

/-- The number `inf_{π ∈ Π} ∑_{e ∈ π} w(e)`, where `Π` is the set of all cutsets. -/
noncomputable def cutsetInf (w : Sym2 V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (π : Set (Sym2 V)) (_ : IsCutset G ρ π), ∑' e : π, w e

/-- The branching-ruin number (1):
`br_r(𝒯) = sup {λ > 0 : inf_{π ∈ Π} ∑_{e ∈ π} |e|^(-λ) > 0}`. -/
noncomputable def branchingRuinNumber : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam)
    (_ : 0 < cutsetInf G ρ fun e ↦ ENNReal.ofReal ((edgeDist G ρ e : ℝ) ^ (-lam))), ENNReal.ofReal lam

/-- The branching number (2): `br(𝒯) = sup {γ ≥ 1 : inf_{π ∈ Π} ∑_{e ∈ π} γ^(-|e|) > 0}`. -/
noncomputable def branchingNumber : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : 1 ≤ γ)
    (_ : 0 < cutsetInf G ρ fun e ↦ ENNReal.ofReal (γ ^ (-(edgeDist G ρ e : ℝ)))), ENNReal.ofReal γ

/-- The number `M_n` of vertices at distance `n` from the root. -/
noncomputable def levelCard (n : ℕ) : ℕ := {v | G.dist ρ v = n}.ncard

/-- The polynomial growth exponent (3):
`gr_p(𝒯) = limsup_{n → ∞} log (1/n ∑_{k = 1}^n M_k) / log n`. -/
noncomputable def growthExponent : EReal :=
  limsup (fun n : ℕ ↦ ((Real.log (1 / n * ∑ k ∈ Finset.Icc 1 n, (levelCard G ρ k : ℝ)) /
    Real.log n : ℝ) : EReal)) atTop

end Tree

/-! ### The random walk in an environment (Section 1.1) -/

section Walk

variable {V : Type*} (G : SimpleGraph V) (ρ : V)

/-- `ω` is an environment on the tree: for each vertex `v` the vector `ω_v = (ω_{v,u})_{u ∈ 𝒩_v}` belongs
to the unit simplex. The numbers `ω v u` for other pairs `v, u` are not used. -/
structure IsEnvironment [G.LocallyFinite] (ω : V → V → ℝ) : Prop where
  nonneg : ∀ v, ∀ u ∈ G.neighborFinset v, 0 ≤ ω v u
  sum_eq_one : ∀ v, ∑ u ∈ G.neighborFinset v, ω v u = 1

variable [MeasurableSpace V]

open scoped Classical in
/-- `Q` is the law on the space of paths of the nearest-neighbour Markov chain `(X_n)` with
`X_0 = v₀` and `P(X_{n+1} = v ∣ X_n = u) = 1{v ∈ 𝒩_u} ω_{u,v}`. -/
structure IsQuenchedLaw (ω : V → V → ℝ) (v₀ : V) (Q : Measure (ℕ → V)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  start : Q {x | x 0 = v₀} = 1
  step : ∀ (n : ℕ) (a : ℕ → V), Q {x | ∀ i ≤ n, x i = a i} ≠ 0 →
    ProbabilityTheory.cond Q {x | ∀ i ≤ n, x i = a i} {x | x (n + 1) = a (n + 1)} =
      ENNReal.ofReal (if G.Adj (a n) (a (n + 1)) then ω (a n) (a (n + 1)) else 0)

/-- The quenched law `P_{ω,v₀}`: the only measure with the properties in `IsQuenchedLaw`. -/
noncomputable def quenchedLaw (ω : V → V → ℝ) (v₀ : V) : Measure (ℕ → V) :=
  Classical.epsilon (IsQuenchedLaw G ω v₀)

/-- The walk in the environment `ω` is recurrent: for each starting point, almost surely every vertex
is visited infinitely often. -/
def IsRecurrent (ω : V → V → ℝ) : Prop :=
  ∀ v₀, ∀ᵐ x ∂quenchedLaw G ω v₀, ∀ v, ∃ᶠ n in atTop, x n = v

/-- The walk in the environment `ω` is transient: for each starting point, almost surely every vertex
is visited finitely often. -/
def IsTransient (ω : V → V → ℝ) : Prop :=
  ∀ v₀, ∀ᵐ x ∂quenchedLaw G ω v₀, ∀ v, ∀ᶠ n in atTop, x n ≠ v

/-- The time `inf {n ≥ 1 : x_n = a}` of the first return to `a`. For `a = ρ` this is `τ⁺`. -/
noncomputable def returnTime (a : V) (x : ℕ → V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ x n = a), (n : ℕ∞)

/-- The walk is positive recurrent: it is recurrent and the expected return times are finite. -/
def IsPositiveRecurrent (ω : V → V → ℝ) : Prop :=
  IsRecurrent G ω ∧ ∀ a, ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂quenchedLaw G ω a < ∞

/-- The walk is null recurrent: it is recurrent and the expected return times are infinite. -/
def IsNullRecurrent (ω : V → V → ℝ) : Prop :=
  IsRecurrent G ω ∧ ∀ a, ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂quenchedLaw G ω a = ∞

/-- The walk is strongly transient: it is transient and `E_{ω,ρ}[τ⁺ ∣ τ⁺ < ∞] < ∞`. -/
def IsStronglyTransient (ω : V → V → ℝ) : Prop :=
  IsTransient G ω ∧ ∫⁻ x, (returnTime ρ x : ℝ≥0∞)
    ∂ProbabilityTheory.cond (quenchedLaw G ω ρ) {x | returnTime ρ x < ⊤} < ∞

/-- The walk is weakly transient: it is transient but not strongly transient. -/
def IsWeaklyTransient (ω : V → V → ℝ) : Prop := IsTransient G ω ∧ ¬IsStronglyTransient G ρ ω

end Walk

/-! ### Random environments (Section 1.1) -/

section RandomEnvironment

variable {V : Type*} (G : SimpleGraph V) (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (env : Ω → V → V → ℝ)

/-- `env` is a random environment on the probability space `(Ω, P)`: the random vectors
`ω_v = (ω_{v,u})_{u ∈ 𝒩_v}` are independent, and `ω_{v,u}` is positive almost surely for neighbours
`u, v`. -/
structure IsRandomEnvironment [G.LocallyFinite] : Prop where
  isEnvironment : ∀ x, IsEnvironment G (env x)
  measurable : ∀ v, ∀ u ∈ G.neighborFinset v, Measurable fun x ↦ env x v u
  indep : iIndepFun (fun v x (u : G.neighborFinset v) ↦ env x v u) P
  pos : ∀ᵐ x ∂P, ∀ v, ∀ u ∈ G.neighborFinset v, 0 < env x v u

/-- The number `A_e(ω)` in (4) for the edge `e = {v⁻¹, v}`: it is `ω_{v⁻¹,v} / ω_{v⁻¹,v⁻²}` if `|v| ≥ 2`,
and `ω_{ρ,v}` if `v ∼ ρ`. -/
noncomputable def ratio (ω : V → V → ℝ) (v : V) : ℝ :=
  if 2 ≤ G.dist ρ v then ω (parent G ρ v) v / ω (parent G ρ v) (parent G ρ (parent G ρ v)) else ω ρ v

/-- The number `|e| log E[A_e^x]` for the edge `e = {v⁻¹, v}`. -/
noncomputable def logMoment (x : ℝ) (v : V) : EReal :=
  (G.dist ρ v : EReal) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P)

/-- The number `φ̄(x) = limsup_{n → ∞} max_{|e| = n} |e| log E[A_e^x]`. -/
noncomputable def upperPhi (x : ℝ) : EReal :=
  limsup (fun n : ℕ ↦ ⨆ (v : V) (_ : G.dist ρ v = n), logMoment G ρ P env x v) atTop

/-- The number `φ̲(x) = liminf_{n → ∞} min_{|e| = n} |e| log E[A_e^x]`. -/
noncomputable def lowerPhi (x : ℝ) : EReal :=
  liminf (fun n : ℕ ↦ ⨅ (v : V) (_ : G.dist ρ v = n), logMoment G ρ P env x v) atTop

/-- The number `q̄ = sup_{x ∈ [0, 1]} (x - φ̄(x))`. -/
noncomputable def upperQ : EReal := ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - upperPhi G ρ P env x)

/-- The number `q̲ = sup_{x ∈ [0, 1]} (x - φ̲(x))`. -/
noncomputable def lowerQ : EReal := ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - lowerPhi G ρ P env x)

end RandomEnvironment

/-! ### Assumption 1.3 and the conditions (6) and (7) -/

section Assumption

variable {V : Type*} (G : SimpleGraph V) (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (env : Ω → V → V → ℝ)

/-- The random variable `B_e = log A_e` for the edge `e = {v⁻¹, v}`. -/
noncomputable def logRatio (v : V) (x : Ω) : ℝ := Real.log (ratio G ρ (env x) v)

/-- The vertices that remain if, `n` times in succession, all leaves other than the root are removed. A
leaf is a vertex with exactly one neighbour. -/
def remaining : ℕ → Set V
  | 0 => Set.univ
  | n + 1 => {v ∈ remaining n | v = ρ ∨ {u ∈ remaining n | G.Adj v u}.ncard ≠ 1}

/-- The set `V_∞` of the vertices of the subtree `𝒯_∞`, which is obtained from `𝒯` by recursively
removing all leaves other than the root. -/
def coreVertices : Set V := ⋂ n, remaining G ρ n

/-- The number `|v_*|`, where `v_*` is `v` if `v ∈ V_∞`, and otherwise the closest ancestor of `v` in
`V_∞`: the largest level of a vertex `u ≤ v` in `V_∞`. -/
noncomputable def coreDepth (v : V) : ℕ :=
  sSup (G.dist ρ '' {u | u ∈ coreVertices G ρ ∧ IsAncestor G ρ u v})

/-- The number of children of `v` in the tree `𝒯_∞`. -/
noncomputable def coreChildCard (v : V) : ℕ := {w ∈ coreVertices G ρ | IsParent G ρ v w}.ncard

/-- The minimum `d_k^-` of the numbers of children in `𝒯_∞` of the vertices of `𝒯_∞` at level `k - 1`. -/
noncomputable def minChildCard (k : ℕ) : ℕ :=
  sInf (coreChildCard G ρ '' {v ∈ coreVertices G ρ | G.dist ρ v = k - 1})

/-- The maximum `d_k^+` of the numbers of children in `𝒯_∞` of the vertices of `𝒯_∞` at level `k - 1`. -/
noncomputable def maxChildCard (k : ℕ) : ℕ :=
  sSup (coreChildCard G ρ '' {v ∈ coreVertices G ρ | G.dist ρ v = k - 1})

/-- Assumption 1.3(a): `lim_{n → ∞} max_{|e| = n} |n E[B_e] + α| = 0`. The expectations are finite for
all edges far from the root by Assumption 1.3(c). -/
def MeanCondition (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |n * ∫ x, logRatio G ρ env v x ∂P + α|) atTop (𝓝 0)

/-- Assumption 1.3(b): for each `δ > 0` there are `m ∈ ℕ` and `K > 0` such that
`|E[(B_e - E[B_e])^j]| ≤ K Var(B_e) j! δ^(-j)` if `|e| ≥ m` and `j ≥ 3`. In particular these moments are
finite. -/
def MomentCondition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ v, m ≤ G.dist ρ v → ∀ j : ℕ, 3 ≤ j →
    Integrable (fun x ↦ (logRatio G ρ env v x - ∫ y, logRatio G ρ env v y ∂P) ^ j) P ∧
    |∫ x, (logRatio G ρ env v x - ∫ y, logRatio G ρ env v y ∂P) ^ j ∂P| ≤
      K * Var[logRatio G ρ env v; P] * j ! * δ⁻¹ ^ j

/-- Assumption 1.3(c): `max_{|e| = n} ∑_{σ ∈ 𝒫_e} Var(B_σ) = o(log n)`. The variances take values in
`[0, ∞]`. -/
def VarianceCondition : Prop :=
  Tendsto (fun n : ℕ ↦ (⨆ (v : V) (_ : G.dist ρ v = n),
    ∑ k ∈ Finset.range n, eVar[logRatio G ρ env ((parent G ρ)^[k] v); P]) /
      ENNReal.ofReal (Real.log n)) atTop (𝓝 0)

/-- Assumption 1.3(d): `∑_{k = 1}^n max_{e ∈ E_∞, |e| = k} Var(B_e) = o(log n)`. -/
def CoreVarianceCondition : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ⨆ (v : V) (_ : v ∈ coreVertices G ρ ∧ G.dist ρ v = k),
    eVar[logRatio G ρ env v; P]) / ENNReal.ofReal (Real.log n)) atTop (𝓝 0)

/-- Condition (6): `lim_n ∑_{k = 1}^n log d_k^- / log n = lim_n ∑_{k = 1}^n log d_k^+ / log n < ∞`. -/
def GrowthCondition : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (minChildCard G ρ k)) / Real.log n)
      atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (maxChildCard G ρ k)) / Real.log n) atTop (𝓝 L)

/-- Condition (7): `lim_n min_{|v| = n} log (1 + |v_*|) / log (1 + n) = 1`. -/
def DepthCondition : Prop :=
  Tendsto (fun n : ℕ ↦ ⨅ v : {v // G.dist ρ v = n},
    Real.log (1 + coreDepth G ρ v) / Real.log (1 + n)) atTop (𝓝 1)

end Assumption

/-! ### Conductances and flows (Section 2.1) -/

section Flow

variable {V : Type*} (G : SimpleGraph V) (ρ : V)

/-- The conductance (9): `c_ω(e) = ∏_{σ ≤ e} A_σ` for the edge `e = {v⁻¹, v}`. -/
noncomputable def conductance (ω : V → V → ℝ) (v : V) : ℝ :=
  ∏ k ∈ Finset.range (G.dist ρ v), ratio G ρ ω ((parent G ρ)^[k] v)

/-- The transition probabilities `c(v, u) / ∑_{w ∈ 𝒩_v} c(v, w)` of the random walk with the
conductances `c(e)`, `e ∈ E`. -/
noncomputable def conductanceEnv [G.LocallyFinite] (c : Sym2 V → ℝ) (v u : V) : ℝ :=
  c s(v, u) / ∑ w ∈ G.neighborFinset v, c s(v, w)

/-- Definition 1: a flow from the root to infinity. Here `θ v u` is the value of the flow on the directed
edge `(v, u)`. -/
structure IsFlow [G.LocallyFinite] (θ : V → V → ℝ) : Prop where
  antisymm : ∀ v, v ≠ ρ → θ v (parent G ρ v) = -θ (parent G ρ v) v
  node_law : ∀ v, v ≠ ρ → ∑ u ∈ G.neighborFinset v, θ v u = 0
  nonneg : ∀ v, v ≠ ρ → 0 ≤ θ (parent G ρ v) v

/-- The strength `‖θ‖ = ∑_{u ∈ 𝒩_ρ} θ(ρ, u)` of a flow. -/
noncomputable def strength [G.LocallyFinite] (θ : V → V → ℝ) : ℝ := ∑ u ∈ G.neighborFinset ρ, θ ρ u

/-- The value `θ(e) = θ(v⁻¹, v)` of a flow on the edge `e = {v⁻¹, v}`. -/
noncomputable def flowAt (θ : V → V → ℝ) (v : V) : ℝ := θ (parent G ρ v) v

/-- The Lyapunov function (10): `f(v) = ∑_{e ∈ 𝒫_v} θ(e) / c(e)`, where `c` is a function of the endpoint
`v` of the edge `{v⁻¹, v}`. -/
noncomputable def lyapunov (c : V → ℝ) (θ : V → V → ℝ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range (G.dist ρ v), flowAt G ρ θ ((parent G ρ)^[k] v) / c ((parent G ρ)^[k] v)

/-- The probability `h_ω^W(v) = P_{ω,v}(τ_W < ∞)` that the walk started from `v` hits the set `W`. -/
noncomputable def hitProb [MeasurableSpace V] (ω : V → V → ℝ) (W : Set V) (v : V) : ℝ :=
  (quenchedLaw G ω v).real {x | ∃ n, x n ∈ W}

open scoped Classical in
/-- The environment `ω̃` in (18). -/
noncomputable def doobTransform [MeasurableSpace V] (ω : V → V → ℝ) (W : Set V) (v u : V) : ℝ :=
  if v ∈ W ∧ u ∉ W then ω v u else hitProb G ω W u / hitProb G ω W v * ω v u

end Flow

/-! ### Percolation (Section 3) -/

section Percolation

variable {V : Type*} (G : SimpleGraph V) (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
  (O : Ω → Set (Sym2 V))

/-- The cluster `𝒦_ρ` of the root, if `o` is the set of the open edges: the connected component of the root
in the graph that consists of the open edges. -/
def cluster (o : Set (Sym2 V)) : Set V := {x | (SimpleGraph.fromEdgeSet (o ∩ G.edgeSet)).Reachable ρ x}

/-- The vertex `z` is `x ∧ y`: the last common vertex of the shortest paths from the root to `x` and to
`y`. -/
def IsMeet (z x y : V) : Prop :=
  (IsAncestor G ρ z x ∧ IsAncestor G ρ z y) ∧
    ∀ w, IsAncestor G ρ w x → IsAncestor G ρ w y → G.dist ρ w ≤ G.dist ρ z

/-- Definition 2: the percolation with the random set `O` of open edges is quasi-independent. -/
def IsQuasiIndependent : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y z, x ≠ ρ → y ≠ ρ → IsMeet G ρ z x y →
    Q.real {ω | x ∈ cluster G ρ (O ω) ∧ y ∈ cluster G ρ (O ω)} * Q.real {ω | z ∈ cluster G ρ (O ω)} ≤
      K * Q.real {ω | x ∈ cluster G ρ (O ω)} * Q.real {ω | y ∈ cluster G ρ (O ω)}

/-- The conductance `ĉ(e) = Q(v ∈ 𝒦_ρ) / Q(e is closed ∣ v⁻¹ ∈ 𝒦_ρ)` adapted to the percolation, for the edge
`e = {v⁻¹, v}`, with values in `[0, ∞]`. We have `ĉ(e) = 0` if and only if `v` is almost surely not in the cluster.
Otherwise `ĉ(e) = ∞` if and only if, almost surely, the edge is open whenever `v⁻¹` is in the cluster. -/
noncomputable def adaptedConductance (v : V) : ℝ≥0∞ :=
  Q {ω | v ∈ cluster G ρ (O ω)} /
    ProbabilityTheory.cond Q {ω | parent G ρ v ∈ cluster G ρ (O ω)} {ω | edge G ρ v ∉ O ω}

end Percolation

/-! ### Sums of independent random variables (Section 4.1) -/

section Sums

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)

/-- The function (21): `ψ_j(x) = j log E[e^{x Y_j}]`, with values in `(-∞, ∞]`. -/
noncomputable def psi (j : ℕ) (x : ℝ) : EReal :=
  (j : EReal) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (x * Y j ω)) ∂P)

/-- The sum `S_k = ∑_{j = 1}^k Y_j`. -/
noncomputable def partialSum (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.Icc 1 k, Y j ω

/-- The process (22): `W_{N,n}(t) = (S_{⌊N n^t⌋} - S_N) / log n`. -/
noncomputable def rescaledSum (N n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (partialSum Y ⌊(N : ℝ) * (n : ℝ) ^ t⌋₊ ω - partialSum Y N ω) / Real.log n

/-- The function (25): `I(y) = sup_{0 < x < 1} (x y - liminf_{j → ∞} ψ_j(x))`. -/
noncomputable def rateFunction (y : ℝ) : EReal :=
  ⨆ x ∈ Set.Ioo (0 : ℝ) 1, (((x * y : ℝ) : EReal) - liminf (fun j ↦ psi P Y j x) atTop)

end Sums

/-! ### The tree `𝒯^{n₀}` (Section 4.2) -/

section Power

variable {V : Type*} (G : SimpleGraph V) (ρ : V)

/-- The set `V^{n₀}` consists of the root and the vertices at the levels `n₀^k`, `k ≥ 0`. -/
abbrev PowerVertex (n₀ : ℕ) : Type _ := {v : V // v = ρ ∨ ∃ k : ℕ, G.dist ρ v = n₀ ^ k}

/-- The tree `𝒯^{n₀} = (V^{n₀}, E^{n₀})`. Its edges are the pairs `{ρ, v}` with `|v| = 1`, and the pairs
`{u, v}` of vertices other than the root with `u ≤ v` and `|v| / |u| = n₀`. -/
def powerGraph (n₀ : ℕ) : SimpleGraph (PowerVertex G ρ n₀) :=
  SimpleGraph.fromRel fun u v ↦ ((u : V) = ρ ∧ G.dist ρ (v : V) = 1) ∨
    ((u : V) ≠ ρ ∧ (v : V) ≠ ρ ∧ IsAncestor G ρ (u : V) v ∧ G.dist ρ (v : V) = n₀ * G.dist ρ (u : V))

end Power

/-! ### Reinforced processes (Sections 1.1, 6 and 7) -/

section Reinforced

variable {V : Type*} (G : SimpleGraph V) (ρ : V) {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)

open scoped Classical in
/-- The number `Ξ_n(e) = ∑_{k = 0}^{n - 1} 1{{y_k, y_{k+1}} = e}` of traversals of the edge `e` up to
time `n`. -/
noncomputable def traversals (y : ℕ → V) (n : ℕ) (e : Sym2 V) : ℕ :=
  ∑ k ∈ Finset.range n, if s(y k, y (k + 1)) = e then 1 else 0

variable [MeasurableSpace V]

open scoped Classical in
/-- `Y` is an edge-reinforced random walk with the parameters `δ(v)`: it starts at the root, and its
transition law is (8), where `𝒢_n = σ(Y_1, …, Y_n)`. -/
structure IsEdgeReinforcedWalk [G.LocallyFinite] (δ : V → ℝ) (Y : ℕ → Ω → V) : Prop where
  measurable : ∀ n, Measurable (Y n)
  start : ∀ᵐ ω ∂P, Y 0 ω = ρ
  step : ∀ n x,
    P⟦{ω | Y (n + 1) ω = x} | ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (Y k) inferInstance⟧ =ᵐ[P]
      fun ω ↦ if G.Adj (Y n ω) x then
        (1 + δ (Y n ω) * traversals (fun k ↦ Y k ω) n s(Y n ω, x)) /
          ∑ v ∈ G.neighborFinset (Y n ω), (1 + δ (Y n ω) * traversals (fun k ↦ Y k ω) n s(Y n ω, v))
        else 0

open scoped Classical in
/-- The number `L(v, t) = ℓ_v + ∫_0^t 1{z_s = v} ds` for a path `z`. -/
noncomputable def localTime {V : Type*} (ℓ : V → ℝ) (z : ℝ → V) (v : V) (t : ℝ) : ℝ :=
  ℓ v + ∫ s in (0 : ℝ)..t, if z s = v then 1 else 0

/-- The time `τ_n = s_0 + … + s_{n-1}` of the `n`-th jump of a process with the holding times
`s_0, s_1, …`. -/
def jumpTime (s : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, s k

open scoped Classical in
/-- `Z` is a jump process on the tree that starts at the root. Its positions are `X_0, X_1, …`, and the
holding times at these positions are `S_0, S_1, …`. Given the `σ`-field `𝒜` and the history up to the
`n`-th jump, the process jumps from `X_n` to the neighbour `u` with the rate `r_n(u)`: with
`R = ∑_{w ∈ 𝒩_{X_n}} r_n(w)`, the conditional probability of `X_{n+1} = u` and `S_n > t` is
`(r_n(u) / R) e^{-R t}`. -/
structure IsJumpProcess [G.LocallyFinite] (𝒜 : MeasurableSpace Ω) (r : ℕ → Ω → V → ℝ)
    (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) : Prop where
  measurable_position : ∀ n, Measurable[mΩ] (X n)
  measurable_time : ∀ n, Measurable[mΩ] (S n)
  start : ∀ᵐ ω ∂P, X 0 ω = ρ
  time_pos : ∀ᵐ ω ∂P, ∀ n, 0 < S n ω
  step : ∀ (n : ℕ) (u : V) (t : ℝ), 0 ≤ t →
    P⟦{ω | X (n + 1) ω = u ∧ t < S n ω} | 𝒜 ⊔ ((⨆ k ∈ Finset.Iic n,
      MeasurableSpace.comap (X k) inferInstance) ⊔ ⨆ k ∈ Finset.Iio n,
        MeasurableSpace.comap (S k) inferInstance)⟧ =ᵐ[P]
      fun ω ↦ if G.Adj (X n ω) u then
        r n ω u / (∑ w ∈ G.neighborFinset (X n ω), r n ω w) *
          Real.exp (-((∑ w ∈ G.neighborFinset (X n ω), r n ω w) * t)) else 0
  path : ∀ᵐ ω ∂P, ∀ n t, jumpTime (fun k ↦ S k ω) n ≤ t → t < jumpTime (fun k ↦ S k ω) (n + 1) →
    Z t ω = X n ω

/-- `Z` is a vertex-reinforced jump process with the initial values `ℓ_v`: the rate of the jump from `v`
to its neighbour `u` at time `t` is `L(u, t)`. This number is constant between two jumps of the process,
because the process does not visit `u` during this time. Hence it is `L(u, τ_n)`, where `τ_n` is the time
of the last jump. -/
def IsVertexReinforcedJumpProcess [G.LocallyFinite] (ℓ : V → ℝ) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
    (S : ℕ → Ω → ℝ) : Prop :=
  IsJumpProcess G ρ P ⊥
    (fun n ω u ↦ localTime ℓ (fun s ↦ Z s ω) u (jumpTime (fun k ↦ S k ω) n)) Z X S

/-- The clock `D(t) = ∑_{v ∈ V} (L(v, t)² - ℓ_v²)` of the time change in Section 7, for a path `z`. The
formula `D(t) = 2 ∫_0^t L(z_s, s) ds` is proved in `Lemmas.lean`. -/
noncomputable def clock {V : Type*} (ℓ : V → ℝ) (z : ℝ → V) (t : ℝ) : ℝ :=
  ∑' v, (localTime ℓ z v t ^ 2 - ℓ v ^ 2)

/-- The time `t ≥ 0` is smaller than the explosion time `s_0 + s_1 + ⋯`, where `s_0, s_1, …` are the
holding times. -/
def BeforeExplosion (s : ℕ → ℝ) (t : ℝ) : Prop := 0 ≤ t ∧ ∃ n, t < jumpTime s n

/-- The Dirichlet distribution with the parameters `a_i > 0`: the law of the vector
`(Γ_i / ∑_j Γ_j)_i`, where the `Γ_i` are independent and have the Gamma distribution with the shape
parameter `a_i` and the rate `1`. -/
noncomputable def dirichletLaw {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measure (ι → ℝ) :=
  (Measure.pi fun i ↦ gammaMeasure (a i) 1).map fun x i ↦ x i / ∑ j, x j

/-- The inverse Gaussian distribution `IG(μ, λ)`, defined by its density. -/
noncomputable def inverseGaussianLaw (μ lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then
    √(lam / (2 * Real.pi * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2 / (2 * μ ^ 2 * x))) else 0)

open scoped Classical in
/-- The rate in Lemma 7.2 of the jumps from `v` to its neighbour `u`, for given values `λ_v` of the
random variables `Λ_v`. It is `ℓ_u λ_u / (2 ℓ_v)` if `v` is the parent of `u`, and `ℓ_u / (2 ℓ_v λ_v)` if
`u` is the parent of `v`. -/
noncomputable def mixtureRate {V : Type*} (G : SimpleGraph V) (ρ : V) (ℓ lam : V → ℝ) (v u : V) : ℝ :=
  if IsParent G ρ v u then 1 / 2 * (ℓ u * lam u / ℓ v) else 1 / 2 * (ℓ u / (ℓ v * lam v))

/-- `Z` is the mixture of Markov jump processes in Lemma 7.2: the random variables `Λ_v`, `v ≠ ρ`, are
independent with `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})`, and conditionally on these random variables `Z` is a Markov
jump process with the rates `mixtureRate`. -/
structure IsMixture [G.LocallyFinite] (ℓ : V → ℝ) (Λ : V → Ω → ℝ) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
    (S : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ v, v ≠ ρ → Measurable (Λ v)
  indep : iIndepFun (fun v : {v // v ≠ ρ} ↦ Λ v) P
  law : ∀ v, v ≠ ρ → P.map (Λ v) = inverseGaussianLaw 1 (ℓ v * ℓ (parent G ρ v))
  process : IsJumpProcess G ρ P (⨆ v : {v // v ≠ ρ}, MeasurableSpace.comap (Λ v) inferInstance)
    (fun n ω u ↦ mixtureRate G ρ ℓ (fun v ↦ Λ v ω) (X n ω) u) Z X S

end Reinforced

/-! ### The boundary of the tree (Section 2.2) -/

section Boundary

variable {V : Type*} (G : SimpleGraph V) (ρ : V)

/-- The metric on the boundary: `d(ξ, η) = 1 / |e|`, where `e` is the last common edge of the rays `ξ` and
`η`, and `d(ξ, η) = 1` if there is no common edge. The number `|e|` is the largest `n` with
`ξ_n = η_n`. -/
def IsBoundaryDist (ξ η : ℕ → V) (r : ℝ) : Prop :=
  (ξ = η ∧ r = 0) ∨
    ∃ n, ξ n = η n ∧ (∀ m, ξ m = η m → m ≤ n) ∧ r = if n = 0 then 1 else 1 / (n : ℝ)

/-- The number `N_ε(𝒳)`: the smallest number of sets with diameter at most `ε` that cover the space. -/
noncomputable def coveringNumber (𝒳 : Type*) [PseudoMetricSpace 𝒳] (ε : ℝ) : ℕ :=
  sInf {n | ∃ C : Fin n → Set 𝒳, (⋃ i, C i) = Set.univ ∧ ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ ε}

/-- The upper Minkowski dimension `limsup_{ε ↓ 0} log N_ε(𝒳) / log (1 / ε)`. -/
noncomputable def upperMinkowskiDimension (𝒳 : Type*) [PseudoMetricSpace 𝒳] : EReal :=
  limsup (fun ε : ℝ ↦ ((Real.log (coveringNumber 𝒳 ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0)

end Boundary

end StatementCheck
