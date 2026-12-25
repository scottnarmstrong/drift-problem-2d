# The main theorems in Lean

[Lean formalization](../README.md)

The Lean text is in [`Statements/Main.lean`](../PlanarDrift/Statements/Main.lean), with the definitions in [`Defs/`](../PlanarDrift/Defs) `Basic`, `Coupling`, `Drift`, `Sobolev` and `Particle`. These files import Mathlib only. The same text is in one file in [`Comparator/Main/Challenge.lean`](../Comparator/Main/Challenge.lean).

**The drift** (`IsRandomDrift P b Q`): on any probability space, `b` is jointly measurable, |b| ≤ 1, (P1)–(P4) hold with the constant Q > 0. Equality of laws and independence refer to the integrals of b over bounded Borel sets.

**Theorem A** (`TheoremA.Stmt`): there are η₀ > 0, C₀, numbers ā(η) ∈ [3/4, 4/3] and random lengths 𝒳(η) ≥ 4, for 0 < η ≤ η₀, such that
- 𝒳(η) is determined by the drift, and P(𝒳(η) > R) ≤ C₀ (log R)^{-100} for all R ≥ 4. So 𝒳(η) is finite almost surely; where it is infinite, nothing is claimed;
- for every bounded Lipschitz domain U there is C such that, for all 0 < η ≤ η₀, every realization, every R ≥ 𝒳(η) and all f ∈ H¹(U), h ∈ H²(U), both Dirichlet problems have exactly one solution, and ‖u_R − ū‖_{L²(U)} ≤ C (log log R / log R)^{1/2} (‖f‖_{H¹(U)} + ‖h‖_{H²(U)}).

**The estimate (1.3)** at a single scale (`SingleScale.Stmt`): there are η₀ > 0 and numbers ā(η) ∈ [3/4, 4/3] such that, for every bounded Lipschitz domain U and every ε > 0, there is C with: for all 0 < η ≤ η₀ and R ≥ 2,
- both Dirichlet problems have exactly one solution, for every realization and all f ∈ H¹(U), h ∈ H²(U);
- there is an event G, determined by the drift, with P(G) ≥ 1 − ε, on which ‖u_R − ū‖_{L²(U)} ≤ C (log R)^{-1/2} (‖f‖_{H¹(U)} + ‖h‖_{H²(U)}) for all f and h.

**Theorem B** (`TheoremB.Stmt`): there are η₀ > 0 and numbers ā(η) for which the conclusion of (1.3) holds, and C such that for 0 < η ≤ η₀
- the particle exists and is unique in law for every realization and every starting point (solution of the martingale problem for Δ − ηb·∇), and its law is a kernel in the realization and the starting point;
- for all r ≥ 1 the integrals which define ā_r and Q_r converge, the matrix in (1.10) is a multiple of the identity, |ā_r − ā| ≤ C g_r, |ĝ_r/g_r − 1| ≤ C g_r^{1/10}, where ĝ_r = η²Q_r/(4πā_r²);
- for all r ≥ 1 with r ≥ g_r^{-1/16}, also |ā_r − ā − 2ā g_r| ≤ C g_r^{11/10};
- ĝ_r log r → 1 and (ā_r − ā) log r → 2ā as r → ∞, for each η.

**Theorem C** (`TheoremC.Stmt`): η₀, C₀, ā and 𝒳 are those of Theorem A, and for every nonempty bounded Lipschitz domain U
- the Dirichlet Laplacian of U has a first eigenvalue λ₁(U) > 0;
- for all 0 < η ≤ η₀, every realization and every R > 0, the problem with f = 0 and boundary values x₁ has exactly one solution u_R;
- almost surely, limsup_{R→∞} (log R / log log R)^{1/2} ‖u_R − x₁‖_{L²(U)} = (8π)^{1/2} / λ₁(U), where R runs through the real numbers.

`MainTheorems.Stmt` in [`Statements/MainTheorems.lean`](../PlanarDrift/Statements/MainTheorems.lean) says that Theorems A, B, C and (1.3) hold with one η₀ and one ā.

**Proposition 7.14** (`MeanDisplacement.Stmt` in [`Statements/Process/Variance.lean`](../PlanarDrift/Statements/Process/Variance.lean)): with ā as in Theorem B there is C such that, for 0 < η ≤ η₀ and all r ≥ 1 with r ≥ g_r^{-1/16}, the integrals converge and
- |𝔼∫|𝐄ˣ[X_{T_r}] − x|² dx − 2ā g_r r²| ≤ C g_r^{11/10} r²;
- |𝔼∫𝐄ˣ|X_{T_r} − 𝐄ˣ[X_{T_r}]|² dx − 4r² ā (1 + (3/2) g_r)| ≤ C g_r^{11/10} r², with x over the unit square.

## Choices of reading

| | The paper | The Lean | Effect |
|---|---|---|---|
| 1 | "a random vector field with \|b\| ≤ 1" (§1.1); inequalities between random fields hold almost everywhere and almost surely (§1.8) | \|b\| ≤ 1 for every realization and every point | Fixes the representative of the field. A field with exceptions on null sets has to be changed there first; the equation of the particle uses the values at points. The corollary [`mainTheorems_ae`](../PlanarDrift/Proofs/Closing/Corollaries.lean) covers fields bounded almost everywhere |
| 2 | (P2) for two sets at distance at least one | for two open sets | Assumes less, so the theorem says more |
| 3 | bounded Lipschitz domain | connectedness is not required | The theorem says more. In Theorem C, U is nonempty, and λ₁(U) is the smallest eigenvalue, which exists for these domains |
| 4 | constants depend only on the law of b | chosen after the probability space and b, before everything else | The usual form. The proof works on the space of drifts and gives constants of the law; the corollary [`mainConstantsOfLaw`](../PlanarDrift/Proofs/Closing/Corollaries.lean) says so for all theorems, and the [comparator](../Comparator/Main/Challenge.lean) contains it |
| 5 | the norms of H¹(U) and H²(U) | sums of the L² norms of the function and its derivatives | Equivalent norms, absorbed in C |
