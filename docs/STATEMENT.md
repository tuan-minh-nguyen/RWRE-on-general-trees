# The statements of the manuscript in Lean

Source: [paper/main.tex](../paper/main.tex). This document quotes the Lean statements of the theorems in Section 1.1 and compares them, and the Lean statements of the lemmas and propositions, with the manuscript. The proofs are described in [PROOF.md](PROOF.md).

The files [Theorems.lean](../StatementCheck/Theorems.lean) and [Lemmas.lean](../StatementCheck/Lemmas.lean) contain the numbered statements of the manuscript. They use Mathlib and the definitions in [Definitions.lean](../StatementCheck/Definitions.lean), which follow the text of the manuscript and use only Mathlib. The library `RWRETrees`, which contains the proofs, describes a tree by the parent of each vertex. Lean checks that the statements in `StatementCheck/` follow from the theorems of the library. Hence only the statements and the definitions in these three files, and the example after Theorem 1.4 in [Examples.lean](../StatementCheck/Examples.lean), have to be compared with the manuscript.

## The model

The tree is a graph `G : SimpleGraph V` with `G.IsTree`, `G.LocallyFinite` and infinitely many vertices, and its root is a vertex `ρ`. Then `G.dist ρ v` is $\lvert v\rvert$, `G.neighborFinset v` is $\mathcal N_v$, and `s(u, v)` is the edge $\lbrace u,v\rbrace$. As in the manuscript, an edge $e=\lbrace v^{-1},v\rbrace$ is often described by its endpoint $v\ne\rho$, so that $\lvert e\rvert=\lvert v\rvert$. The path from the root to $v$ consists of the vertices $v,v^{-1},v^{-2},\dots$, which are written as `(parent G ρ)^[k] v`. Quantities that can be infinite have values in $[0,\infty]$, written `ℝ≥0∞`, or in $[-\infty,\infty]$, written `EReal`.

### The tree

```lean
def IsParent (u v : V) : Prop := G.Adj u v ∧ G.dist ρ v = G.dist ρ u + 1

noncomputable def parent (v : V) : V := @Classical.epsilon V ⟨v⟩ fun u ↦ IsParent G ρ u v

noncomputable def edge (v : V) : Sym2 V := s(parent G ρ v, v)

noncomputable def edgeDist (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v ↦ max (G.dist ρ u) (G.dist ρ v), fun _ _ ↦ max_comm _ _⟩

def IsAncestor (u v : V) : Prop := G.dist ρ v = G.dist ρ u + G.dist u v

structure IsRay (ξ : ℕ → V) : Prop where
  zero : ξ 0 = ρ
  adj : ∀ i, G.Adj (ξ i) (ξ (i + 1))
  injective : Function.Injective ξ

def Separates (π : Set (Sym2 V)) : Prop := ∀ ξ, IsRay G ρ ξ → ∃ i, s(ξ i, ξ (i + 1)) ∈ π

def IsCutset (π : Set (Sym2 V)) : Prop := Minimal (Separates G ρ) π

noncomputable def cutsetInf (w : Sym2 V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (π : Set (Sym2 V)) (_ : IsCutset G ρ π), ∑' e : π, w e

noncomputable def branchingRuinNumber : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam)
    (_ : 0 < cutsetInf G ρ fun e ↦ ENNReal.ofReal ((edgeDist G ρ e : ℝ) ^ (-lam))), ENNReal.ofReal lam

noncomputable def branchingNumber : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : 1 ≤ γ)
    (_ : 0 < cutsetInf G ρ fun e ↦ ENNReal.ofReal (γ ^ (-(edgeDist G ρ e : ℝ)))), ENNReal.ofReal γ

noncomputable def levelCard (n : ℕ) : ℕ := {v | G.dist ρ v = n}.ncard

noncomputable def growthExponent : EReal :=
  limsup (fun n : ℕ ↦ ((Real.log (1 / n * ∑ k ∈ Finset.Icc 1 n, (levelCard G ρ k : ℝ)) /
    Real.log n : ℝ) : EReal)) atTop
```

### The random walk in random environment

`Measure (ℕ → V)` is the set of the measures on the space of paths, `∀ᵐ x ∂Q` means "for $Q$-almost every $x$", `∃ᶠ n in atTop` means "for infinitely many $n$", `∀ᶠ n in atTop` means "for all sufficiently large $n$", and `∫⁻` is an integral with values in $[0,\infty]$.

```lean
structure IsEnvironment [G.LocallyFinite] (ω : V → V → ℝ) : Prop where
  nonneg : ∀ v, ∀ u ∈ G.neighborFinset v, 0 ≤ ω v u
  sum_eq_one : ∀ v, ∑ u ∈ G.neighborFinset v, ω v u = 1

structure IsQuenchedLaw (ω : V → V → ℝ) (v₀ : V) (Q : Measure (ℕ → V)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  start : Q {x | x 0 = v₀} = 1
  step : ∀ (n : ℕ) (a : ℕ → V), Q {x | ∀ i ≤ n, x i = a i} ≠ 0 →
    ProbabilityTheory.cond Q {x | ∀ i ≤ n, x i = a i} {x | x (n + 1) = a (n + 1)} =
      ENNReal.ofReal (if G.Adj (a n) (a (n + 1)) then ω (a n) (a (n + 1)) else 0)

noncomputable def quenchedLaw (ω : V → V → ℝ) (v₀ : V) : Measure (ℕ → V) :=
  Classical.epsilon (IsQuenchedLaw G ω v₀)

def IsRecurrent (ω : V → V → ℝ) : Prop :=
  ∀ v₀, ∀ᵐ x ∂quenchedLaw G ω v₀, ∀ v, ∃ᶠ n in atTop, x n = v

def IsTransient (ω : V → V → ℝ) : Prop :=
  ∀ v₀, ∀ᵐ x ∂quenchedLaw G ω v₀, ∀ v, ∀ᶠ n in atTop, x n ≠ v

noncomputable def returnTime (a : V) (x : ℕ → V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ x n = a), (n : ℕ∞)

def IsPositiveRecurrent (ω : V → V → ℝ) : Prop :=
  IsRecurrent G ω ∧ ∀ a, ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂quenchedLaw G ω a < ∞

def IsNullRecurrent (ω : V → V → ℝ) : Prop :=
  IsRecurrent G ω ∧ ∀ a, ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂quenchedLaw G ω a = ∞

def IsStronglyTransient (ω : V → V → ℝ) : Prop :=
  IsTransient G ω ∧ ∫⁻ x, (returnTime ρ x : ℝ≥0∞)
    ∂ProbabilityTheory.cond (quenchedLaw G ω ρ) {x | returnTime ρ x < ⊤} < ∞

def IsWeaklyTransient (ω : V → V → ℝ) : Prop := IsTransient G ω ∧ ¬IsStronglyTransient G ρ ω

structure IsRandomEnvironment [G.LocallyFinite] : Prop where
  isEnvironment : ∀ x, IsEnvironment G (env x)
  measurable : ∀ v, ∀ u ∈ G.neighborFinset v, Measurable fun x ↦ env x v u
  indep : iIndepFun (fun v x (u : G.neighborFinset v) ↦ env x v u) P
  pos : ∀ᵐ x ∂P, ∀ v, ∀ u ∈ G.neighborFinset v, 0 < env x v u
```

There is exactly one law with the properties in `IsQuenchedLaw` ([`existsUnique_isQuenchedLaw`](../StatementCheck/Walks.lean)).

### The exponents, Assumption 1.3 and the conditions (6) and (7)

`eVar[X; P]` is the variance of $X$ with values in $[0,\infty]$. If it is finite, then `Var[X; P]` is the variance as a real number.

```lean
noncomputable def ratio (ω : V → V → ℝ) (v : V) : ℝ :=
  if 2 ≤ G.dist ρ v then ω (parent G ρ v) v / ω (parent G ρ v) (parent G ρ (parent G ρ v)) else ω ρ v

noncomputable def logMoment (x : ℝ) (v : V) : EReal :=
  (G.dist ρ v : EReal) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P)

noncomputable def upperPhi (x : ℝ) : EReal :=
  limsup (fun n : ℕ ↦ ⨆ (v : V) (_ : G.dist ρ v = n), logMoment G ρ P env x v) atTop

noncomputable def lowerPhi (x : ℝ) : EReal :=
  liminf (fun n : ℕ ↦ ⨅ (v : V) (_ : G.dist ρ v = n), logMoment G ρ P env x v) atTop

noncomputable def upperQ : EReal := ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - upperPhi G ρ P env x)

noncomputable def lowerQ : EReal := ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - lowerPhi G ρ P env x)

noncomputable def logRatio (v : V) (x : Ω) : ℝ := Real.log (ratio G ρ (env x) v)

def remaining : ℕ → Set V
  | 0 => Set.univ
  | n + 1 => {v ∈ remaining n | v = ρ ∨ {u ∈ remaining n | G.Adj v u}.ncard ≠ 1}

def coreVertices : Set V := ⋂ n, remaining G ρ n

noncomputable def coreDepth (v : V) : ℕ :=
  sSup (G.dist ρ '' {u | u ∈ coreVertices G ρ ∧ IsAncestor G ρ u v})

noncomputable def coreChildCard (v : V) : ℕ := {w ∈ coreVertices G ρ | IsParent G ρ v w}.ncard

noncomputable def minChildCard (k : ℕ) : ℕ :=
  sInf (coreChildCard G ρ '' {v ∈ coreVertices G ρ | G.dist ρ v = k - 1})

noncomputable def maxChildCard (k : ℕ) : ℕ :=
  sSup (coreChildCard G ρ '' {v ∈ coreVertices G ρ | G.dist ρ v = k - 1})

def MeanCondition (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |n * ∫ x, logRatio G ρ env v x ∂P + α|) atTop (𝓝 0)

def MomentCondition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ v, m ≤ G.dist ρ v → ∀ j : ℕ, 3 ≤ j →
    Integrable (fun x ↦ (logRatio G ρ env v x - ∫ y, logRatio G ρ env v y ∂P) ^ j) P ∧
    |∫ x, (logRatio G ρ env v x - ∫ y, logRatio G ρ env v y ∂P) ^ j ∂P| ≤
      K * Var[logRatio G ρ env v; P] * j ! * δ⁻¹ ^ j

def VarianceCondition : Prop :=
  Tendsto (fun n : ℕ ↦ (⨆ (v : V) (_ : G.dist ρ v = n),
    ∑ k ∈ Finset.range n, eVar[logRatio G ρ env ((parent G ρ)^[k] v); P]) /
      ENNReal.ofReal (Real.log n)) atTop (𝓝 0)

def CoreVarianceCondition : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ⨆ (v : V) (_ : v ∈ coreVertices G ρ ∧ G.dist ρ v = k),
    eVar[logRatio G ρ env v; P]) / ENNReal.ofReal (Real.log n)) atTop (𝓝 0)

def GrowthCondition : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (minChildCard G ρ k)) / Real.log n)
      atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (maxChildCard G ρ k)) / Real.log n) atTop (𝓝 L)

def DepthCondition : Prop :=
  Tendsto (fun n : ℕ ↦ ⨅ v : {v // G.dist ρ v = n},
    Real.log (1 + coreDepth G ρ v) / Real.log (1 + n)) atTop (𝓝 1)
```

### The reinforced processes

`P⟦A | m⟧` is the conditional probability of the event $A$ given the $\sigma$-field $m$, and `MeasurableSpace.comap X inferInstance` is the $\sigma$-field that is generated by $X$.

```lean
noncomputable def traversals (y : ℕ → V) (n : ℕ) (e : Sym2 V) : ℕ :=
  ∑ k ∈ Finset.range n, if s(y k, y (k + 1)) = e then 1 else 0

structure IsEdgeReinforcedWalk [G.LocallyFinite] (δ : V → ℝ) (Y : ℕ → Ω → V) : Prop where
  measurable : ∀ n, Measurable (Y n)
  start : ∀ᵐ ω ∂P, Y 0 ω = ρ
  step : ∀ n x,
    P⟦{ω | Y (n + 1) ω = x} | ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (Y k) inferInstance⟧ =ᵐ[P]
      fun ω ↦ if G.Adj (Y n ω) x then
        (1 + δ (Y n ω) * traversals (fun k ↦ Y k ω) n s(Y n ω, x)) /
          ∑ v ∈ G.neighborFinset (Y n ω), (1 + δ (Y n ω) * traversals (fun k ↦ Y k ω) n s(Y n ω, v))
        else 0

noncomputable def localTime {V : Type*} (ℓ : V → ℝ) (z : ℝ → V) (v : V) (t : ℝ) : ℝ :=
  ℓ v + ∫ s in (0 : ℝ)..t, if z s = v then 1 else 0

def jumpTime (s : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, s k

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

def IsVertexReinforcedJumpProcess [G.LocallyFinite] (ℓ : V → ℝ) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
    (S : ℕ → Ω → ℝ) : Prop :=
  IsJumpProcess G ρ P ⊥
    (fun n ω u ↦ localTime ℓ (fun s ↦ Z s ω) u (jumpTime (fun k ↦ S k ω) n)) Z X S
```

### The definitions for the lemmas

The following definitions occur only in the statements of the lemmas and propositions. Conductances and flows ([(9)](../paper/main.tex#L474), [Definition 1](../paper/main.tex#L488), [(10)](../paper/main.tex#L498)) and the walk that is conditioned to hit a set ([Section 2.3](../paper/main.tex#L658)):

```lean
noncomputable def conductance (ω : V → V → ℝ) (v : V) : ℝ :=
  ∏ k ∈ Finset.range (G.dist ρ v), ratio G ρ ω ((parent G ρ)^[k] v)

noncomputable def conductanceEnv [G.LocallyFinite] (c : Sym2 V → ℝ) (v u : V) : ℝ :=
  c s(v, u) / ∑ w ∈ G.neighborFinset v, c s(v, w)

structure IsFlow [G.LocallyFinite] (θ : V → V → ℝ) : Prop where
  antisymm : ∀ v, v ≠ ρ → θ v (parent G ρ v) = -θ (parent G ρ v) v
  node_law : ∀ v, v ≠ ρ → ∑ u ∈ G.neighborFinset v, θ v u = 0
  nonneg : ∀ v, v ≠ ρ → 0 ≤ θ (parent G ρ v) v

noncomputable def strength [G.LocallyFinite] (θ : V → V → ℝ) : ℝ := ∑ u ∈ G.neighborFinset ρ, θ ρ u

noncomputable def flowAt (θ : V → V → ℝ) (v : V) : ℝ := θ (parent G ρ v) v

noncomputable def lyapunov (c : V → ℝ) (θ : V → V → ℝ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range (G.dist ρ v), flowAt G ρ θ ((parent G ρ)^[k] v) / c ((parent G ρ)^[k] v)

noncomputable def hitProb [MeasurableSpace V] (ω : V → V → ℝ) (W : Set V) (v : V) : ℝ :=
  (quenchedLaw G ω v).real {x | ∃ n, x n ∈ W}

noncomputable def doobTransform [MeasurableSpace V] (ω : V → V → ℝ) (W : Set V) (v u : V) : ℝ :=
  if v ∈ W ∧ u ∉ W then ω v u else hitProb G ω W u / hitProb G ω W v * ω v u
```

Percolation ([Section 3](../paper/main.tex#L697)):

```lean
def cluster (o : Set (Sym2 V)) : Set V := {x | (SimpleGraph.fromEdgeSet (o ∩ G.edgeSet)).Reachable ρ x}

def IsMeet (z x y : V) : Prop :=
  (IsAncestor G ρ z x ∧ IsAncestor G ρ z y) ∧
    ∀ w, IsAncestor G ρ w x → IsAncestor G ρ w y → G.dist ρ w ≤ G.dist ρ z

def IsQuasiIndependent : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y z, x ≠ ρ → y ≠ ρ → IsMeet G ρ z x y →
    Q.real {ω | x ∈ cluster G ρ (O ω) ∧ y ∈ cluster G ρ (O ω)} * Q.real {ω | z ∈ cluster G ρ (O ω)} ≤
      K * Q.real {ω | x ∈ cluster G ρ (O ω)} * Q.real {ω | y ∈ cluster G ρ (O ω)}

noncomputable def adaptedConductance (v : V) : ℝ≥0∞ :=
  Q {ω | v ∈ cluster G ρ (O ω)} /
    ProbabilityTheory.cond Q {ω | parent G ρ v ∈ cluster G ρ (O ω)} {ω | edge G ρ v ∉ O ω}
```

Sums of independent random variables ([Section 4.1](../paper/main.tex#L780)) and the tree $\mathcal T^{n_0}$ ([Section 4.2](../paper/main.tex#L966)):

```lean
noncomputable def psi (j : ℕ) (x : ℝ) : EReal :=
  (j : EReal) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (x * Y j ω)) ∂P)

noncomputable def partialSum (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.Icc 1 k, Y j ω

noncomputable def rescaledSum (N n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (partialSum Y ⌊(N : ℝ) * (n : ℝ) ^ t⌋₊ ω - partialSum Y N ω) / Real.log n

noncomputable def rateFunction (y : ℝ) : EReal :=
  ⨆ x ∈ Set.Ioo (0 : ℝ) 1, (((x * y : ℝ) : EReal) - liminf (fun j ↦ psi P Y j x) atTop)

abbrev PowerVertex (n₀ : ℕ) : Type _ := {v : V // v = ρ ∨ ∃ k : ℕ, G.dist ρ v = n₀ ^ k}

def powerGraph (n₀ : ℕ) : SimpleGraph (PowerVertex G ρ n₀) :=
  SimpleGraph.fromRel fun u v ↦ ((u : V) = ρ ∧ G.dist ρ (v : V) = 1) ∨
    ((u : V) ≠ ρ ∧ (v : V) ≠ ρ ∧ IsAncestor G ρ (u : V) v ∧ G.dist ρ (v : V) = n₀ * G.dist ρ (u : V))
```

The Dirichlet distribution ([Lemma 6.1](../paper/main.tex#L1406)), the time change of the vertex-reinforced jump process ([Section 7](../paper/main.tex#L1523)), the inverse Gaussian distribution and the mixture of Markov jump processes ([Lemma 7.2](../paper/main.tex#L1534)):

```lean
noncomputable def dirichletLaw {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measure (ι → ℝ) :=
  (Measure.pi fun i ↦ gammaMeasure (a i) 1).map fun x i ↦ x i / ∑ j, x j

noncomputable def clock {V : Type*} (ℓ : V → ℝ) (z : ℝ → V) (t : ℝ) : ℝ :=
  ∑' v, (localTime ℓ z v t ^ 2 - ℓ v ^ 2)

def BeforeExplosion (s : ℕ → ℝ) (t : ℝ) : Prop := 0 ≤ t ∧ ∃ n, t < jumpTime s n

noncomputable def inverseGaussianLaw (μ lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then
    √(lam / (2 * Real.pi * x ^ 3)) * Real.exp (-(lam * (x - μ) ^ 2 / (2 * μ ^ 2 * x))) else 0)

noncomputable def mixtureRate {V : Type*} (G : SimpleGraph V) (ρ : V) (ℓ lam : V → ℝ) (v u : V) : ℝ :=
  if IsParent G ρ v u then 1 / 2 * (ℓ u * lam u / ℓ v) else 1 / 2 * (ℓ u / (ℓ v * lam v))

structure IsMixture [G.LocallyFinite] (ℓ : V → ℝ) (Λ : V → Ω → ℝ) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
    (S : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ v, v ≠ ρ → Measurable (Λ v)
  indep : iIndepFun (fun v : {v // v ≠ ρ} ↦ Λ v) P
  law : ∀ v, v ≠ ρ → P.map (Λ v) = inverseGaussianLaw 1 (ℓ v * ℓ (parent G ρ v))
  process : IsJumpProcess G ρ P (⨆ v : {v // v ≠ ρ}, MeasurableSpace.comap (Λ v) inferInstance)
    (fun n ω u ↦ mixtureRate G ρ ℓ (fun v ↦ Λ v ω) (X n ω) u) Z X S
```

The boundary of the tree ([Section 2.2](../paper/main.tex#L547)):

```lean
def IsBoundaryDist (ξ η : ℕ → V) (r : ℝ) : Prop :=
  (ξ = η ∧ r = 0) ∨
    ∃ n, ξ n = η n ∧ (∀ m, ξ m = η m → m ≤ n) ∧ r = if n = 0 then 1 else 1 / (n : ℝ)

noncomputable def coveringNumber (𝒳 : Type*) [PseudoMetricSpace 𝒳] (ε : ℝ) : ℕ :=
  sInf {n | ∃ C : Fin n → Set 𝒳, (⋃ i, C i) = Set.univ ∧ ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ ε}

noncomputable def upperMinkowskiDimension (𝒳 : Type*) [PseudoMetricSpace 𝒳] : EReal :=
  limsup (fun ε : ℝ ↦ ((Real.log (coveringNumber 𝒳 ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0)
```

## The theorems of Section 1.1

### Theorem 1.1 and Corollary 1.2

[Theorem 1.1](../paper/main.tex#L174) · [Corollary 1.2](../paper/main.tex#L182)

```lean
theorem theorem_1_1
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env) :
    -- the process is a.s. recurrent if `br_r(𝒯) < q̄`
    ((branchingRuinNumber G ρ : EReal) < upperQ G ρ P env → ∀ᵐ ω ∂P, IsRecurrent G (env ω)) ∧
    -- it is a.s. transient if `br_r(𝒯) > q̲` and `φ̄(x) < ∞` for every `x ∈ [0, 1)`
    ((branchingRuinNumber G ρ : EReal) > lowerQ G ρ P env →
      (∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi G ρ P env x < ⊤) → ∀ᵐ ω ∂P, IsTransient G (env ω))

theorem corollary_1_2
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- a proper, lower semicontinuous, convex function `φ : ℝ → (-∞, ∞]` with `φ(0) = 0`, finite on `[0, 1]`
    (φ : ℝ → EReal) (_φ_proper : ∀ x, φ x ≠ ⊥) (_φ_lsc : LowerSemicontinuous φ)
    (_φ_convex : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (_φ_zero : φ 0 = 0)
    (φ_finite : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x < ⊤)
    -- the condition (5)
    (condition_5 : ∀ x, φ x < ⊤ → lowerPhi G ρ P env x = φ x ∧ upperPhi G ρ P env x = φ x)
    -- the number `q = sup_{x ∈ [0, 1]} (x - φ(x))`
    (q : EReal) (q_def : q = ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x)) :
    ((branchingRuinNumber G ρ : EReal) > q → ∀ᵐ ω ∂P, IsTransient G (env ω)) ∧
    ((branchingRuinNumber G ρ : EReal) < q → ∀ᵐ ω ∂P, IsRecurrent G (env ω))
```

### Theorem 1.4

[Assumption 1.3](../paper/main.tex#L209) · [Theorem 1.4](../paper/main.tex#L226)

```lean
theorem theorem_1_4_a
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (growth_finite : growthExponent G ρ < ⊤)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- Assumption 1.3(a)-(c)
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) :
    -- the phase transition between transience and recurrence
    ((α : EReal) < (branchingRuinNumber G ρ : EReal) - 1 → ∀ᵐ ω ∂P, IsTransient G (env ω)) ∧
    ((α : EReal) > (branchingRuinNumber G ρ : EReal) - 1 → ∀ᵐ ω ∂P, IsRecurrent G (env ω)) ∧
    -- the phase transition between null recurrence and positive recurrence
    ((branchingRuinNumber G ρ : EReal) - 1 < α → (α : EReal) < growthExponent G ρ + 1 →
      ∀ᵐ ω ∂P, IsNullRecurrent G (env ω)) ∧
    ((α : EReal) > growthExponent G ρ + 1 → ∀ᵐ ω ∂P, IsPositiveRecurrent G (env ω))

theorem theorem_1_4_b
    -- the tree, with the conditions (6) and (7)
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (growth_finite : growthExponent G ρ < ⊤)
    (condition_6 : GrowthCondition G ρ) (condition_7 : DepthCondition G ρ)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- Assumption 1.3
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) (assumption_d : CoreVarianceCondition G ρ P env) :
    -- the phase transition between strong transience and weak transience
    ((α : EReal) < 2 * (branchingRuinNumber G ρ : EReal) - growthExponent G ρ - 3 →
      ∀ᵐ ω ∂P, IsStronglyTransient G ρ (env ω)) ∧
    (2 * (branchingRuinNumber G ρ : EReal) - growthExponent G ρ - 3 < α →
      (α : EReal) < (branchingRuinNumber G ρ : EReal) - 1 →
        ∀ᵐ ω ∂P, IsWeaklyTransient G ρ (env ω))
```

### Theorem 1.5

[Theorem 1.5](../paper/main.tex#L262)

```lean
theorem theorem_1_5
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the edge-reinforced random walk with the parameters `δ(v) > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (δ : V → ℝ)
    (δ_pos : ∀ v, 0 < δ v) (Y : ℕ → Ω → V) (isEdgeReinforcedWalk : IsEdgeReinforcedWalk G ρ P δ Y)
    -- `max_{|v| = n} |n δ(v) - β| → 0` for some `β > 0`
    (β : ℝ) (β_pos : 0 < β)
    (limit : Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |n * δ v - β|) atTop (𝓝 0))
    -- the number `q_β`
    (q : ℝ) (q_def : q = if β ≤ 1 / 3 then 1 - β else (1 + β) ^ 2 / (8 * β)) :
    -- `Y` is a.s. recurrent if `br_r(𝒯) < q_β`: every vertex is visited infinitely often
    (branchingRuinNumber G ρ < ENNReal.ofReal q → ∀ᵐ ω ∂P, ∀ v, ∃ᶠ n in atTop, Y n ω = v) ∧
    -- `Y` is a.s. transient if `br_r(𝒯) > q_β`: every vertex is visited finitely often
    (branchingRuinNumber G ρ > ENNReal.ofReal q → ∀ᵐ ω ∂P, ∀ v, ∀ᶠ n in atTop, Y n ω ≠ v)
```

### Theorem 1.6

[Theorem 1.6](../paper/main.tex#L293)

```lean
theorem theorem_1_6
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (branchingNumber_finite : branchingNumber G ρ < ∞)
    -- the vertex-reinforced jump process with the initial values `ℓ_v > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℓ : V → ℝ)
    (ℓ_pos : ∀ v, 0 < ℓ v) (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ)
    (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S)
    -- `max_{|v| = n} |ℓ_v / √n - γ| → 0` for some `γ > 0`
    (γ : ℝ) (γ_pos : 0 < γ)
    (limit : Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |ℓ v / √n - γ|) atTop (𝓝 0)) :
    -- `Z` is a.s. recurrent if `br_r(𝒯) < 1 / (8 γ²)`: every vertex is visited at arbitrarily large times
    (branchingRuinNumber G ρ < ENNReal.ofReal (1 / (8 * γ ^ 2)) →
      ∀ᵐ ω ∂P, ∀ v, ∀ t, ∃ s ≥ t, Z s ω = v) ∧
    -- `Z` is a.s. transient if `br_r(𝒯) > 1 / (8 γ²)`: every vertex is not visited after some time
    (branchingRuinNumber G ρ > ENNReal.ofReal (1 / (8 * γ ^ 2)) →
      ∀ᵐ ω ∂P, ∀ v, ∃ t, ∀ s ≥ t, Z s ω ≠ v)
```

### The theorems of the library

| Statement | Theorem of the library |
| --- | --- |
| [`theorem_1_1`](../StatementCheck/Theorems.lean) | [`IsRandomEnv.criterion`](../RWRETrees/Main/Criterion.lean) |
| [`corollary_1_2`](../StatementCheck/Theorems.lean) | [`IsRandomEnv.sharp_criterion`](../RWRETrees/Main/Criterion.lean) |
| [`theorem_1_4_a`](../StatementCheck/Theorems.lean) | [`AsymptoticDrift.recurrence_transience`](../RWRETrees/Main/PhaseTransition.lean) |
| [`theorem_1_4_b`](../StatementCheck/Theorems.lean) | [`AsymptoticDrift.strong_weak_transience`](../RWRETrees/Main/PhaseTransition.lean) |
| [`theorem_1_5`](../StatementCheck/Theorems.lean) | [`IsERRW.recurrence_transience`](../RWRETrees/Main/EdgeReinforced.lean) |
| [`theorem_1_6`](../StatementCheck/Theorems.lean) | [`IsVRJP.recurrence_transience`](../RWRETrees/Main/VertexReinforced.lean) |

The files [Trees.lean](../StatementCheck/Trees.lean), [Walks.lean](../StatementCheck/Walks.lean), [Drift.lean](../StatementCheck/Drift.lean), [Flows.lean](../StatementCheck/Flows.lean), [Boundary.lean](../StatementCheck/Boundary.lean), [Sums.lean](../StatementCheck/Sums.lean) and [Reinforced.lean](../StatementCheck/Reinforced.lean) contain the proofs that the definitions in `Definitions.lean` agree with those of the library. They also show that these definitions have the intended meaning. For example, each vertex $v\ne\rho$ has exactly one parent ([`existsUnique_isParent`](../StatementCheck/Trees.lean)), a set of edges is a cutset if and only if each infinite self-avoiding path from the root uses exactly one of its edges and each of its edges is used by such a path ([`Represents.isCutset_iff`](../StatementCheck/Trees.lean)), and the metric in Section 2.2 makes the set of these paths a metric space ([`Represents.exists_boundary`](../StatementCheck/Boundary.lean)).

## Comparison with the manuscript

### Premises

The table contains every variable, hypothesis and instance argument of the six theorems above. *Standing* means a standing assumption of Section 1.1 of the manuscript, *stated* means a premise that is stated in the theorem or in the text that introduces it, *typing* means a declaration of the objects without mathematical content, and *reading* means that a passage of the manuscript is made precise.

| Argument in Lean | Class | Manuscript |
| --- | --- | --- |
| `V`, `G : SimpleGraph V`, `ρ : V` | typing | the vertices, the edges and the root of $\mathcal T$ |
| `[MeasurableSpace V]`, `[DiscreteMeasurableSpace V]` | typing | all subsets of $V$ are measurable |
| `[Infinite V]`, `[G.LocallyFinite]`, `isTree` | standing | $\mathcal T$ is an infinite locally finite tree, [Section 1.1](../paper/main.tex#L100) |
| `Ω`, `[MeasurableSpace Ω]`, `P : Measure Ω`, `[IsProbabilityMeasure P]` | standing | the probability space, [Section 1.1](../paper/main.tex#L103). In Lean it is arbitrary, and the environment is a random variable on it. |
| `env`, `isRandomEnvironment` | standing | the random environment: the vectors $\omega_v$ are independent, and $\omega_{v,u}\gt0$ almost surely for neighbours $u$, $v$ |
| `φ`, `_φ_proper`, `_φ_lsc`, `_φ_convex`, `_φ_zero`, `φ_finite`, `condition_5` | stated | the function $\varphi$ and (5) in Corollary 1.2 |
| `q`, `q_def` in Corollary 1.2 and in Theorem 1.5 | stated | the definitions of $q$ and $q_\beta$ |
| `growth_finite` | stated | $\mathrm{gr_p}(\mathcal T)\lt\infty$ in Theorem 1.4 |
| `α`, `assumption_a`, `assumption_b`, `assumption_c` | stated | Assumption 1.3(a)–(c) |
| `assumption_d`, `condition_6`, `condition_7` | stated | Assumption 1.3(d), (6) and (7) in Theorem 1.4(b) |
| `δ`, `δ_pos`, `Y`, `isEdgeReinforcedWalk` | stated | the edge-reinforced random walk, [Section 1.1](../paper/main.tex#L254) |
| `β`, `β_pos`, `limit` in Theorem 1.5 | stated | $\max_{\lvert v\rvert=n}\lvert n\delta(v)-\beta\rvert\to0$ for some $\beta\gt0$ |
| `branchingNumber_finite` | stated | $\mathrm{br}(\mathcal T)\lt\infty$, in the text before Theorem 1.6 |
| `ℓ`, `ℓ_pos`, `Z` | stated | the vertex-reinforced jump process, [Section 1.1](../paper/main.tex#L288) |
| `X`, `S`, `isVertexReinforcedJumpProcess` | reading | the positions and the holding times of the process, see below |
| `γ`, `γ_pos`, `limit` in Theorem 1.6 | stated | $\max_{\lvert v\rvert=n}\lvert\ell_v/\sqrt n-\gamma\rvert\to0$ for some $\gamma\gt0$ |

The proof of Corollary 1.2 does not use that $\varphi$ is proper, lower semicontinuous and convex and that $\varphi(0)=0$. The corresponding hypotheses are part of the Lean statement; the underscore in their names means that they are not used.

### Readings

In the following places the text of the manuscript leaves a choice, or Lean needs a more precise formulation.

* **Recurrence and transience.** The walk in a fixed environment is recurrent if for each starting point almost surely every vertex is visited infinitely often, and it is transient if for each starting point almost surely every vertex is visited only finitely often. It is positive recurrent (null recurrent) if it is recurrent and the expected return times of all vertices are finite (infinite). Since the walk is irreducible, the choice of the starting point and of the vertex does not matter ([`Env.isTransient_or_isRecurrent`](../RWRETrees/Walk/Recurrence.lean), [`Env.isRecurrent_iff`](../RWRETrees/Walk/Recurrence.lean), [`Env.isTransient_iff`](../RWRETrees/Walk/Recurrence.lean), [`Env.HasConductance.isPositiveRecurrent_iff`](../RWRETrees/Walk/ReturnTime.lean), [`Env.HasConductance.isNullRecurrent_iff`](../RWRETrees/Walk/ReturnTime.lean)). A statement that holds almost surely holds for almost every environment, as in the manuscript.
* **The reinforced processes** are not Markov chains. The edge-reinforced random walk is almost surely recurrent (transient) if almost surely every vertex is visited infinitely often (finitely often). The vertex-reinforced jump process is almost surely recurrent (transient) if almost surely for each vertex the set of the times that the process spends there is unbounded (bounded).
* **The vertex-reinforced jump process.** The manuscript describes the process by $\mathbb P(Z_{t+h}=v\mid\mathcal H_t)=L(v,t)h+o(h)$ on the event $\lbrace Z_t\sim v\rbrace$, and more precisely by its jumps: given $\mathcal H_t$, the process jumps to each neighbour $v$ of its position with the rate $L(v,t)$, and it has no other jumps. In Lean the process is given by its positions $X_0,X_1,\dots$ and its holding times $S_0,S_1,\dots$ Given the past up to the $n$-th jump, which takes place at the time $\tau_n=S_0+\dots+S_{n-1}$, the next jump leads to the neighbour $u$ of $X_n$ and happens after a time larger than $s$ with probability $\frac{r(u)}Re^{-Rs}$, where $r(u)=L(u,\tau_n)$ and $R$ is the sum of these rates over the neighbours of $X_n$. The numbers $L(u,t)$ for the neighbours $u$ of $X_n$ do not change before the next jump. A process of this form exists for all positive $\ell_v$ ([`exists_isVertexReinforcedJumpProcess`](../StatementCheck/Examples.lean)). If it does not explode, which is true under the assumptions of Theorem 1.6 by Lemma 7.1, and if the random variables $Z_t$ are measurable, then it satisfies the formula above ([`vertexReinforcedJumpProcess_transition_law`](../StatementCheck/Examples.lean)). In this theorem $h$ tends to $0$ along an arbitrary sequence of positive numbers, because the conditional probability is defined up to a null set for each $h$. We do not claim the converse. The formula holds almost surely for each fixed $t$, and alone it does not exclude further jumps at random times, for example one unit of time after the first jump.
* **Assumption 1.3.** The expectation in (a) and the moments in (b) are those of real random variables, so that they have to exist. For the edges far from the root the expectation exists by (c), where the variances have values in $[0,\infty]$. The existence of the moments is a part of (b).
* **The tree $\mathcal T_\infty$.** The leaves other than the root are removed step by step, and $V_\infty$ is the set of the vertices that are never removed. A leaf is a vertex with exactly one neighbour in the remaining tree. The number $\lvert v_\ast\rvert$ is the largest level of a vertex of $V_\infty$ on the path from the root to $v$.
* **Cutsets.** A cutset is a minimal set of edges that separates the root from infinity. In particular, each infinite self-avoiding path from the root uses exactly one edge of the cutset ([`RootedTree.IsCutset.existsUnique`](../RWRETrees/Tree/Ray.lean)). If the set of $\lambda$ in (1) is empty, then $\mathrm{br_r}(\mathcal T)=0$.
* **Adapted conductances.** In Lean the number $\widehat c(e)$ in [Section 3](../paper/main.tex#L712) for the edge $e=\lbrace u^{-1},u\rbrace$ has values in $[0,\infty]$. It is zero if and only if $u$ is almost surely not connected to the root. Otherwise it is infinite if and only if, almost surely, the edge $e$ is open whenever $u^{-1}$ is connected to the root. This occurs in the proof of Theorem 1.1, where all edges at the root are open. A random walk with infinite conductances is not defined, and therefore Lemma 3.1 expresses its transience by the criterion in Proposition 2.2: there is a unit flow $\theta$ such that the sums $\sum_{e\in\mathcal P_v}\theta(e)/\widehat c(e)$ are bounded. In $[0,\infty]$ Lean defines $x/0=\infty$ for $x\gt0$, $0/0=0$ and $x/\infty=0$. Hence the flow uses only edges with $\widehat c(e)\gt0$, and the edges with $\widehat c(e)=\infty$ do not contribute to the sums. If all conductances belong to $(0,\infty)$, then this criterion is equivalent to the transience of the random walk ([`isTransient_conductanceEnv_iff`](../StatementCheck/Lemmas.lean)).
* **The Dirichlet distribution** with the parameters $a_i\gt0$ is defined as the law of $\Gamma_i/\sum_j\Gamma_j$, where the $\Gamma_i$ are independent and have the Gamma distributions with the shape parameters $a_i$ and the rate $1$.

### Conventions

* **Expectations** of non-negative random variables have values in $[0,\infty]$ and exist without any assumption. The expectation $\mathbb E[A_e^x]$ and its logarithm can be infinite. Mathlib assigns the value $0$ to the usual integral of a function that is not integrable. In the hypotheses of the theorems of Section 1.1 this could occur only for $\mathbb E[B_e]$ and the moments of $B_e$; see "Assumption 1.3" above. In Theorem 4.3 the integrability of $I(\gamma')$ is a part of the statement.
* **Derivatives.** Mathlib assigns the value $0$ to the derivative at a point where a function is not differentiable. In Proposition 4.2 the functions $\psi_j$ are twice differentiable at $\lambda_j$, and in Theorem 4.3 the absolutely continuous function $\gamma$ is differentiable almost everywhere.
* **Extended real numbers.** The numbers $\overline\varphi(x)$, $\underline\varphi(x)$, $\overline q$, $\underline q$ and $\mathrm{gr_p}(\mathcal T)$ have values in $[-\infty,\infty]$, and $\mathrm{br_r}(\mathcal T)$ and $\mathrm{br}(\mathcal T)$ have values in $[0,\infty]$. The comparisons in the theorems are comparisons of such numbers.
* **The conditional expectation** $E_{\omega,\rho}[\tau^+\mid\tau^+\lt\infty]$ is the expectation with respect to the law $P_{\omega,\rho}(\cdot\mid\tau^+\lt\infty)$. For almost every environment the event $\tau^+\lt\infty$ has a positive probability.
* **Null sets.** In (4) a denominator can be zero on a null set of environments. Lean defines $x/0=0$ for real numbers, and this does not change the statements. The conditional probabilities given an event of probability zero are $0$ in Lean; in the second inequality of Definition 2 both sides are then zero. Lean also defines $\log0=0$ and $1/0=0$ for real numbers. This concerns $\log A_e$ on the null set where $A_e=0$, and the terms for $n\le1$ in the limits as $n\to\infty$.
* **The values `ω v u`** for vertices $u$, $v$ that are not neighbours have no influence on the statements.
* **Sequences** are indexed by $0,1,2,\dots$ in Lean. The random variables $Y_1,Y_2,\dots$ in Section 4.1 are therefore accompanied by a random variable $Y_0$, which does not occur in the assertions; one can take $Y_0=0$. In the same way there is a random variable $U_\rho$ in Lemma 4.6.
* **Maxima and minima** over the edges or vertices at the level $n$ are suprema and infima over finite sets that are not empty.

### The lemmas

The table refers to [Lemmas.lean](../StatementCheck/Lemmas.lean). The corresponding theorems of the library are listed in [statement_check.lean](../scripts/statement_check.lean).

| Manuscript | Lean | Remarks |
| --- | --- | --- |
| [Proposition 2.1](../paper/main.tex#L482) | [`proposition_2_1`](../StatementCheck/Lemmas.lean) | none |
| [Proposition 2.2](../paper/main.tex#L512) | [`proposition_2_2`](../StatementCheck/Lemmas.lean) | none |
| $\dim_{\mathcal H}(\partial\mathcal T)=\mathrm{br_r}(\mathcal T)$ in [Section 2.2](../paper/main.tex#L547) | [`hausdorff_dimension`](../StatementCheck/Lemmas.lean) | The Hausdorff dimension is that of Mathlib. The boundary is any metric space whose points are the infinite self-avoiding paths from the root, with the metric $d$. The tree may be finite. |
| [Proposition 2.3](../paper/main.tex#L578) | [`proposition_2_3`](../StatementCheck/Lemmas.lean) | The conductances are positive numbers. |
| [Proposition 2.4](../paper/main.tex#L609) | [`proposition_2_4`](../StatementCheck/Lemmas.lean) | none |
| [Proposition 2.5](../paper/main.tex#L637) | [`proposition_2_5`](../StatementCheck/Lemmas.lean) | none |
| [Proposition 2.6](../paper/main.tex#L673) | [`proposition_2_6`](../StatementCheck/Lemmas.lean) | The statement contains that $\widetilde\omega$ is an environment. The numbers $\omega_{v,u}$ may be zero. |
| [Proposition 2.7](../paper/main.tex#L680) | [`proposition_2_7`](../StatementCheck/Lemmas.lean) | The starting vertex is omitted, because transience does not depend on it. |
| [Lemma 3.1](../paper/main.tex#L713) | [`lemma_3_1`](../StatementCheck/Lemmas.lean), and [`lemma_3_1_of_isTransient`](../StatementCheck/Lemmas.lean) for conductances in $(0,\infty)$ | The adapted conductances have values in $[0,\infty]$; see "Adapted conductances" above. |
| [Proposition 3.2](../paper/main.tex#L721) | [`proposition_3_2`](../StatementCheck/Lemmas.lean) | In part (b) there is an event with positive probability on which the assertion holds. The subtree $\mathcal T^\ast$ contains the root and is given by its set of vertices. |
| [Proposition 4.1](../paper/main.tex#L790) | [`proposition_4_1`](../StatementCheck/Lemmas.lean) | $\gamma$ is an arbitrary function on $[0,1]$. |
| [Proposition 4.2](../paper/main.tex#L809) | [`proposition_4_2`](../StatementCheck/Lemmas.lean) | The bound for $n$ is chosen before $N$, the random variables and the numbers $\lambda_j$. |
| [Theorem 4.3](../paper/main.tex#L846) | [`theorem_4_3`](../StatementCheck/Lemmas.lean) | The statement contains that $I$ is finite and non-negative and that $I(\gamma')$ is integrable. The bound for $n$ does not depend on $N$. |
| [Proposition 4.4](../paper/main.tex#L930) | [`proposition_4_4`](../StatementCheck/Lemmas.lean) | The constant $C_{\lambda,b}$ is chosen before the random variables, $n$ and $C$. |
| [Lemma 4.5](../paper/main.tex#L974) | [`lemma_4_5`](../StatementCheck/Lemmas.lean) | The statement contains that $\mathcal T^{n_0}$ is a tree. The power $n_0^{\mathrm{br_r}(\mathcal T)}$ can be infinite. |
| [Lemma 4.6](../paper/main.tex#L1033) | [`lemma_4_6`](../StatementCheck/Lemmas.lean) | The [assumptions at the beginning of Section 4.4](../paper/main.tex#L1026) are hypotheses. The random variables $U_u$ need not be independent of each other. |
| [Proposition 5.1](../paper/main.tex#L1126) | [`proposition_5_1`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 5.2](../paper/main.tex#L1176) | [`lemma_5_2`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 6.1](../paper/main.tex#L1406) | [`lemma_6_1`](../StatementCheck/Lemmas.lean) | The assertion is that the law of $\mathbf Y$ is the annealed law of the random walk in the environment (59). |
| [Lemma 7.1](../paper/main.tex#L1497) | [`lemma_7_1`](../StatementCheck/Lemmas.lean) | The assertion is that the times of the jumps tend to infinity almost surely. |
| [Lemma 7.2](../paper/main.tex#L1534) | [`lemma_7_2`](../StatementCheck/Lemmas.lean) | The assertion is the equality of the finite-dimensional distributions. Neither process is assumed to be non-explosive, and the processes have no value after the explosion. The probabilities of the events that there is no value at some of the times follow by taking complements. |
| [Lemma A.1](../paper/main.tex#L1611) | [`lemma_A_1`](../StatementCheck/Lemmas.lean) | none |
| [Proposition B.1](../paper/main.tex#L1621) | [`proposition_B_1`](../StatementCheck/Lemmas.lean) | The root may have exactly one neighbour. The boundary is as in the statement on the Hausdorff dimension. |
| [Lemma B.2](../paper/main.tex#L1670) | [`lemma_B_2`](../StatementCheck/Lemmas.lean) | none |
| [Lemma C.1](../paper/main.tex#L1692) | [`lemma_C_1`](../StatementCheck/Lemmas.lean) | none |

The following assertions in the text, which have no number, are formalised as well.

| Manuscript | Lean |
| --- | --- |
| $\mathsf P_{v_0}(\cdot)=\int P_{\omega,v_0}(\cdot)\mathrm d\mathbb P(\omega)$ is a [probability measure](../paper/main.tex#L107) on the space of the nearest-neighbour trajectories | [`exists_annealedLaw`](../StatementCheck/Lemmas.lean) |
| The second formula in [(3)](../paper/main.tex#L127) | [`growthExponent_eq_sub_one`](../StatementCheck/Lemmas.lean) |
| $\mathrm{gr_p}(\mathcal T)+1$ is the [abscissa of convergence](../paper/main.tex#L134) of $\mathcal M(s)$ | [`abscissa_of_convergence`](../StatementCheck/Lemmas.lean) |
| The random variables $A_e$ on a ray are [independent](../paper/main.tex#L159) | [`independent_on_ray`](../StatementCheck/Lemmas.lean) |
| If (5) holds, then [$\log\mathbb E[A_e^x]\to0$ as $\lvert e\rvert\to\infty$](../paper/main.tex#L197) for each $x$ with $\varphi(x)\lt\infty$ | [`log_moment_tendsto_zero`](../StatementCheck/Lemmas.lean) |
| The [example after Theorem 1.4](../paper/main.tex#L246), with the formula for $\log\mathbb E[A_e^x]$ | [`example_after_theorem_1_4`](../StatementCheck/Examples.lean) |
| [The function $h_\omega^W$](../paper/main.tex#L658) is harmonic on $V\setminus W$ | [`hitProb_eq_sum`](../StatementCheck/Lemmas.lean) |
| The two inequalities in [Definition 2](../paper/main.tex#L702) are equivalent | [`isQuasiIndependent_iff_cond`](../StatementCheck/Lemmas.lean) |
| $D(t)=2\int_0^tL(Z_s,s)\mathrm ds$ in [Section 7](../paper/main.tex#L1523), for the times before the explosion | [`clock_eq_integral`](../StatementCheck/Lemmas.lean) |

[Section 1.1](../paper/main.tex#L137) also says that $\mathrm{br_r}(\mathcal T)$ is the Hausdorff dimension of $\partial\mathcal T$ and that $\mathrm{gr_p}(\mathcal T)$ is its upper Minkowski dimension if $\mathcal T$ has no leaves. These assertions are the statement in Section 2.2 and Proposition B.1 in the table above. The assumption that $\mathcal T$ has no leaves cannot be omitted: if $n^2$ leaves are attached to each vertex $n$ of the half-line, then $\mathrm{gr_p}(\mathcal T)=2$, but $\partial\mathcal T$ consists of one point.

In the example after Theorem 1.4 the manuscript does not specify the distribution of $B_e$ for $\lvert e\rvert=1$. The Lean statement assumes that the variance of $B_e$ is finite for these edges. If it is infinite for an edge of $\mathcal T_\infty$ with $\lvert e\rvert=1$, then Assumption 1.3(c) is not satisfied.

### The hypotheses can be satisfied

[Examples.lean](../StatementCheck/Examples.lean) contains environments and processes that satisfy the hypotheses.

* **Theorem 1.1 and Corollary 1.2.** The simple random walk on an infinite locally finite tree is the random walk in the environment $\omega_{v,u}=1/\deg(v)$. It satisfies the hypotheses of Corollary 1.2 with $\varphi=0$ and $q=1$ ([`simpleRandomWalk_example`](../StatementCheck/Examples.lean)).
* **Theorem 1.4.** On each infinite locally finite tree and for each $\alpha\in\mathbb R$ there is a random environment as in the [example after Theorem 1.4](../paper/main.tex#L246), where $B_e$ has the normal distribution with mean $-\alpha/\lvert e\rvert$ ([`exists_example_after_theorem_1_4`](../StatementCheck/Examples.lean)). It satisfies Assumption 1.3, but neither of the two criteria in Theorem 1.1. On the half-line, where $\mathrm{br_r}(\mathcal T)=\mathrm{gr_p}(\mathcal T)=0$, the conditions (6) and (7) hold as well ([`halfLine_example`](../StatementCheck/Examples.lean)). By Theorem 1.4 the walk in this example is transient for $\alpha\lt-1$, null recurrent for $-1\lt\alpha\lt1$ and positive recurrent for $\alpha\gt1$, and it is strongly transient for $\alpha\lt-3$ and weakly transient for $-3\lt\alpha\lt-1$. Hence each phase in the theorem occurs.
* **Theorems 1.5 and 1.6.** On each infinite locally finite tree and for all positive parameters there are an edge-reinforced random walk ([`exists_isEdgeReinforcedWalk`](../StatementCheck/Examples.lean)) and a vertex-reinforced jump process ([`exists_isVertexReinforcedJumpProcess`](../StatementCheck/Examples.lean)). The parameters can be chosen such that the assumptions on $\delta(v)$ and $\ell_v$ in the theorems are satisfied for given $\beta\gt0$ and $\gamma\gt0$ ([`exists_reinforcement_parameters`](../StatementCheck/Examples.lean), [`exists_initial_values`](../StatementCheck/Examples.lean)). Theorem 1.6 also assumes that $\mathrm{br}(\mathcal T)\lt\infty$. For the half-line the processes in the two theorems are recurrent. For the binary tree they are transient, because $\mathrm{br}(\mathcal T)=2$ and $\mathrm{br_r}(\mathcal T)=\infty$ ([`binaryTree_example`](../StatementCheck/Examples.lean)).
* **Lemma 3.1.** The [proof of Proposition 3.2(b)](../paper/main.tex#L734) verifies the assumptions of the lemma for the percolations in part (b) of this proposition. An example is the percolation on the binary tree in which the edges are open independently of each other with a probability $p\gt1/2$.
* **Lemma 4.6.** If $\mathrm{br_r}(\mathcal T)\gt1$, for example for the binary tree, then the simple random walk satisfies the assumptions, since $\overline\varphi=\underline\varphi=0$ and $\underline q=1$. Here the probability space has to carry the random variables $U_u$ as well.
* **Lemmas 6.1 and 7.2.** There are a random environment with given Dirichlet distributions ([`exists_dirichletEnvironment`](../StatementCheck/Examples.lean)) and a mixture of Markov jump processes as in Lemma 7.2 ([`exists_isMixture`](../StatementCheck/Examples.lean)).

### How the comparison was made

The comparison is a reading of the two texts and not a machine check. It was made on 28 December 2026 by AI agents, which were all instances of Claude.

The agent that wrote the Lean code compared the statements and the definitions with the manuscript. Two agents that had not written the code repeated the comparison, one for Section 1.1 and one for the lemmas and propositions. Before they opened the Lean files of this repository, they wrote their own Lean versions of the definitions and the statements from the LaTeX text. They classified the hypotheses of each statement as in the table above, and they looked for hypotheses that are not in the manuscript, for hypotheses that cannot be satisfied, and for conventions of Lean that change the meaning. They also proved in Lean that their own versions of the numbered statements follow from the statements in this repository. The only exception is Lemma 7.2: their version concerns the joint law of the positions and the holding times, and they deduced it from the corresponding theorem of the library. Two of their versions of assertions without a number are not true in this generality. The example after Theorem 1.4 needs an assumption on the edges with $\lvert e\rvert=1$, and formula (12) in [Section 2.2](../paper/main.tex#L547) needs $\delta\lt1$. The manuscript now contains the condition $0\lt\delta\lt1$, and for these $\delta$ the formula is proved in the library ([`RootedTree.hausdorffPre_eq_iInf_level`](../RWRETrees/Appendix/Hausdorff.lean)).

The two agents found one statement that did not agree with the manuscript. Lemma 3.1 was stated only for adapted conductances in $(0,\infty)$, and this excluded edges that are open almost surely. It was replaced by the present statement. The other findings concerned some of the assertions without a number and the explanations in this document. For instance, the example after Theorem 1.4 was stated for one environment, and it is now stated for all environments with the given distributions. The assertions on the annealed law and on the limit of $\log\mathbb E[A_e^x]$ were added after these findings. The agents checked all changes again.

The same two agents compared the Lean proofs with the arguments of the manuscript, step by step, one for Sections 5 to 7 and one for the other parts. In most places where a proof took another route, it was replaced by the argument of the manuscript. The remaining differences are listed in [PROOF.md](PROOF.md#differences-from-the-manuscript). For one step, the law and the conductances (61) of the discrete-time process in the [proof of Theorem 1.6](../paper/main.tex#L1537), the Lean proof follows a proposal by the first of these agents. Its comparison of this step is therefore not independent. The second agent compared this step with the manuscript and found that the Lean proof follows the text.

The manuscript was revised after this comparison. These passages are different now:

- 29 December 2026: the [definition of the cutsets](../paper/main.tex#L114), the [dimensions of the boundary](../paper/main.tex#L137) in Section 1.1, [Corollary 1.2](../paper/main.tex#L182), [Theorem 1.4(a)](../paper/main.tex#L226), the [vertex-reinforced jump process](../paper/main.tex#L288), [Proposition 2.1](../paper/main.tex#L482) and [formula (12)](../paper/main.tex#L547). In Proposition 2.1 only one word changed: the process is now called the random walk "among" and not "with" the conductances.
- 30 December 2026, first revision, wording of eight passages in Section 1.1: the [notation for the ancestors of a vertex](../paper/main.tex#L100), the [branching-ruin number](../paper/main.tex#L115), the [abscissa of convergence](../paper/main.tex#L134), [recurrence and transience](../paper/main.tex#L140), the [random variables $A_e$](../paper/main.tex#L155), [Assumption 1.3](../paper/main.tex#L209), the [edge-reinforced random walk](../paper/main.tex#L254) and the [vertex-reinforced jump process](../paper/main.tex#L288). No formula in these eight passages has a new meaning.
- 30 December 2026, second revision: in the definition of a [random environment](../paper/main.tex#L103) an edge is now written $\lbrace u,v\rbrace$ and not $(u,v)$; in [Definition 2](../paper/main.tex#L702) the percolation is now called $\mathbf Q$ and not $\mathbf Q_p$; in [Proposition 2.3](../paper/main.tex#L578) the condition $\min_{e\in\pi}\lvert e\rvert\ge n$, which was not used in the conclusion, was deleted; and in the definitions of [percolations and clusters](../paper/main.tex#L697), of the [adapted conductances](../paper/main.tex#L712) and of a [Dirichlet series](../paper/main.tex#L1606) some terms are now printed in bold.
- 30 December 2026, third revision, punctuation and grammar of nine passages: the [notation for the ancestors of a vertex](../paper/main.tex#L100), the [quenched and the annealed law](../paper/main.tex#L107), the [cutsets](../paper/main.tex#L114), [recurrence and transience](../paper/main.tex#L140), the [vertex-reinforced jump process](../paper/main.tex#L288), the [hitting probabilities](../paper/main.tex#L658), [percolations and clusters](../paper/main.tex#L697), the [Dirichlet series](../paper/main.tex#L1606) and [Proposition 2.4](../paper/main.tex#L609).

The agent that wrote the Lean code compared all these passages again. In the Lean statement of Proposition 2.3 the hypothesis with the number $n$ was deleted, as in the manuscript. The other Lean statements were not changed. All of them agree with the revised text. The two other agents did not repeat their comparison.

These agents are instances of the same AI model, so that their readings are not fully independent. The record does not contain a comparison by a mathematician. For such a comparison the statements and the definitions quoted or linked above have to be read together with the corresponding passages of the manuscript.
