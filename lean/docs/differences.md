# Differences between the Lean and the text of the paper

[Lean formalization](../README.md) · [Correspondence with the paper](correspondence.md)

The Lean proves Theorems A, B and C, the estimate (1.3) and Proposition 7.14 as they are stated in the paper, and in two points it proves slightly more (V8, V15). The proof has the architecture of the paper: the same gauge, the same induction statement 𝒮(R), the same propositions in Section 4 up to the changes in V2, V3 and V5, and the same order of the sections.

But the Lean is not a translation of the text line by line. Some internal statements are weaker or have another form, and in some places the argument is another one. This page lists the major differences.

## In short

- **Almost no Fourier analysis.** The paper uses Fourier series, the Floquet–Bloch decomposition or Plancherel's identity in §§6.3, 6.4, 7.1, 7.3, 7.5, 7.6, 7.9 and 7.10. There the Lean works in physical space, with Neumann series, parity and integration by parts (V1, V13, V18, V19, V21, V23). In the proof of the main theorems Fourier analysis remains at three places: Fourier series on a circle in §8.5, the expansion of a test function in §11.4, and the Fourier transform of the Gaussian, which gives that of the kernel of (θ−Δ)⁻¹.
- **No stochastic processes in the estimates.** Where the paper follows the particle, the Lean uses resolvents (V3). The particle appears only when Theorem B and Proposition 7.14 are stated and deduced. Its existence and uniqueness are proved (V17).
- **Other norms.** Triadic averages on squares take the place of the fractional Sobolev norms (V6).
- **Steps in place of derivatives.** The paper differentiates in the length r. The Lean compares the lengths r and r' ≤ 2r (V2).
- **Direct estimates in place of compactness** (V11, V12, V24).
- **Theorems from the literature are proved or avoided**, often by another argument. See the [table below](#theorems-from-the-literature).

## What the Lean does not contain

The main theorems do not need the following statements in the form of the paper. **Lean has not checked them; for them there is only the argument in the paper, if it gives one.**

- **The bounds of derivatives in r or K:** (4.3) in Proposition 4.3, those in Lemmas 7.5, 7.6, 7.8, 7.9 and 7.12 and in Propositions 7.10, 7.11 and 7.13, and (7.34). The Lean bounds the differences between two lengths (V2).
- **Proposition 4.5, Lemma 7.3 and (5.9) as statements about the paths of the particle.** The Lean proves the bounds for a number which is defined by the resolvent in a disk. That this number is the probability of leaving the disk is not proved (V3).
- **Proposition 4.6 with the norm of H^{3/4}(U).** The Lean has the norm of L²(U) (V5) and two further statements which are enough for Theorem C (V11).
- **Lemma 8.4, and Lemmas 8.2 and 8.5 in general.** For Lemma 8.5 the Lean has two cases: in a Lipschitz domain the equation of u with the norm of L², and in squares both equations with every right side, but only with zero boundary values (V5).
- **Lemma 8.7 for measures G ≥ 0.** The Lean compares the potentials in two domains for functions G ≥ 0 in L².
- **Lemma 7.5 for p ≠ 0, and the derivatives in p in Lemma 7.9 (ii).** The errors in Lemma 7.6 (ii), (7.20), (7.37) and (7.38) are larger in Lean (V1, V13).
- **Lemma 7.7 on the weighted spaces 𝒴ₙ** (V20).
- **Lemma 7.8 (i), (ii) for every number of clusters**, and the factor K⁻² for a dot. The Lean sums over all configurations, with the bound for the largest number of clusters.
- **The boundary values in Lemma 9.6.** The Lean proves that some positive solution ŵ in the disk satisfies the bound, and not that it is the one which is equal to ρ_S on the boundary. No later step uses the boundary values.
- **In Section 6:** Lemma 6.5 for f outside H¹ (V19), the linear dependence on p in Lemma 6.1, and that ρ_r and k_r are in W^{1,4}_loc.
- **The error C g² for the sum of the covariances in the proof of (13.5).** The Lean has g^{3/2}. It proves (13.5) itself (V14).
- **The heuristics** of Sections 1 and 2, and the remarks which the paper states without a proof, such as the invariance principle.

## Statements and definitions

| No. | Place | The paper | The Lean | Reason |
|---|---|---|---|---|
| V2 | Proposition 4.3, §7.3, §§7.5–7.9 | Bounds of the derivatives in r and in K, (4.3) | Differences between lengths r ≤ r' ≤ 2r, and induction over these steps. No bound of a derivative is stated, in particular (4.3) is omitted. In Lemma 7.12, (7.23) and (7.34) the combination 𝒟 of three lengths is applied to the function and not to its derivative. Proposition 7.13 compares only the values | Differences are enough. The paper uses (4.3) in the proof of Proposition 4.4; there the Lean sums over dyadic lengths |
| V4 | Section 3 and later | The space of the drifts with the weak topology of L²_loc, which is compact and metrizable (§1.8) | The space of the drifts with the norm of L² with the weight (1+\|x\|)⁻³, which is Polish. The main theorems are stated for a general probability space and transferred at the end | Conditional laws exist, and the fields are continuous functions of the drift |
| V5 | Proposition 4.6, (8.3), Lemmas 8.2, 8.4 and 8.5 | The norm of H^{3/4}(U) on the left, for every Lipschitz domain, for both equations and with every right side in H^{−9/10}(U) | In a Lipschitz domain: the norm of L²(U), for the equation of u only (`Good.DirichletGauged`). In squares: both equations, every right side in L² with the bound by its norm in H^{−9/10}, zero boundary values, the norm of H^{9/10} (`Good.DirichletSquare`). (8.3) and Lemma 8.2 in squares. Lemma 8.4 has no counterpart; an estimate in a boundary layer takes its place (`Bg.LipLayer`) | Theorem A needs only the norm of L², and no other case is used. For Theorem C see V11 |
| V6 | Sections 6–13, §3.3 | Norms of H^{±1/10}, H^{±9/10}, H^{8/9}, H^{3/4} on squares | Triadic averages on squares: P_s for H^s, its dual N_s for H^{−s}, and ‖f‖ + N_s(∇f) for H^{1−s}, with 0 < s < 1/2, and its dual (`Defs/Norms.lean`) | The norms are equivalent; this is well known and not proved in Lean. The main theorems do not contain them |
| V7 | §9.2, Lemma 9.5 | w_a solves 𝓛\*w_a = 0 in B_{Fh}(a) with boundary values one; Γ_a^F depends on the field in B_{Fh}(a) | `localSol`: the solution of 𝓛\*w = 1 on the annulus B_{2Fh}(a) ∖ B_{Fh}(a), zero elsewhere, in B_{2Fh}(a) with zero boundary values. `localTerm` depends on the field in B_{2Fh}(a), and squares of side 4Fh + 1 take the place of 2Fh + 1 | The solution is a potential of the killed resolvent. The proof uses of w_a only that it is a positive solution near a, chosen by the field near a, with translation covariance |
| V8 | §§1.1, 7.9 | (P2) for all pairs of sets at distance at least one; the covariance of b vanishes for \|z\| ≥ 1 | Independence for pairs of open sets at distance at least one; the covariance vanishes for \|z\| > 1 | The hypothesis is weaker, so the main theorems say more. No later step uses \|z\| = 1 |
| V9 | §9.1, (9.7) | The local increment f⁽ⁿ⁾ depends on the drift in a disk B_{nℓ}(x) | It depends on the drift in a square around the cell of x (`localIncrement`), and it is defined by the killed resolvent (V3) | Same estimates; squares fit the grid |
| V10 | §§11.2, 12.5 | Almost surely, a locally good square has a completion | The statements which use a completion assume that there is one (`IsCompletion`, `FewBad`). The null set is removed where they are applied | The deterministic lemmas hold for every drift |
| V15 | Theorems A and C, (1.3) | U is a bounded Lipschitz domain; in Theorem C, λ₁(U) is its first eigenvalue | U need not be connected. The unique solvability is part of the statements, for Theorem C also the existence and the positivity of the first eigenvalue | The Lean statements say more |
| V16 | §§1.4, 3.1, 5.1, 6.1 | 𝖯_r is defined by the particle, and ρ_r as (1+r²𝓛\*)⁻¹1. That ρ_r is bounded is proved by a contraction for small r (Lemma 5.1), and in general by three convolutions and the weak Harnack inequality | The kernels of the resolvents in the plane and in open sets are defined by explicit series (`Defs/Resolvent.lean`). The equation, the uniqueness and the bounds of ρ_r and 1/ρ_r are proved from the series (`Resolvent.Solves`, `Gauge.Density`) | One explicit object for all η and r, with a measurable dependence on the drift |
| V20 | Lemma 7.7, (7.13)–(7.15) | 1−γ𝖯̃ is inverted on the weighted spaces 𝒴ₙ, 0 ≤ n ≤ 40, and ã is defined by the resolvent 𝖯̃_θ | There are no spaces 𝒴ₙ and no operator 𝖯̃. The series solves the equation w = 𝖱(q + γ𝖣w), with a bound at every point and an exponential weight. ã is defined by the formula which one obtains after \|y−x\|² is expanded (`modifiedDiffusivity`) | The bound with the exponential weight contains the bounds in all 𝒴ₙ. Only the images of x_i and \|x\|² are needed |

## Proofs

| No. | Place | The paper | The Lean | Reason |
|---|---|---|---|---|
| V1 | §7.3, Lemma 7.9 (ii) | The mean resolvent by Bloch fibers for all p, and 51 integrations by parts in p | A Neumann series in physical space and parity, see [the mean resolvent](mean-resolvent.md). Lemma 7.5 is proved only at p = 0, as sums over all positions. The decay is exponential and not a power. The factor in Lemma 7.6 (ii) is εK instead of ε; for short bonds a separate statement has ε + (εK)³ (`Flow.MeanShort`) | No complex fibers are needed, and the factor εK is enough |
| V3 | Lemma 7.3, Proposition 4.5, (5.8), (5.9), Lemma 11.8 and all other places with paths | The particle, exit times, the strong Markov property | Resolvents in the plane and in open sets, and the maximum principle. The probability of leaving a set U is replaced by one minus the mass of the resolvent in U (`exitProb`). In (5.8) the drift is set to zero outside a disk; in the paper the particle is stopped there | The estimates need no paths. The particle enters only when Theorem B and Proposition 7.14 are stated and deduced |
| V11 | Theorem C, §13.3 | u_R − ū is bounded in H^{3/4}(U) by Cδ, and its extension by zero in H^{3/4}(ℝ²); a subsequence converges in L²(U) | Two statements take the place of H^{3/4}: `Good.DirichletWeighted`, the bound with the weight dist(x, ∂U)^{−5/4}, and `Good.DirichletCompact`, the approximation by averages over finitely many sets which depend on U and ε only | Both follow from the bound in H^{3/4}(U). They are proved from the dual problem and the equation in the interior |
| V12 | §13.3, (13.9) | ψ is approximated by test functions in H^{5/4}(ℝ²); a subsequence | ψ is multiplied by a cut-off near ∂U and mollified (`Bg.LayerCutoff`, `Bg.MollifyLaplace`, `Bg.TestLaplacian`); the layer is estimated with the weight of V11. Finitely many F at once take the place of a subsequence (`Bg.SupTest`) | Same conclusion, without the norm of H^{3/4} |
| V13 | Proposition 7.14, §7.10, (7.37), (7.38) | Fourier transform on the torus; the errors are Λ(εK² + 1) in (7.38) and Λ(ε²K⁻² + ε³ + ε⁴K) in (7.37) | The kernel of the square of the free resolvent (`Bg.YukawaSquare`), as in V1; the errors are Λ(εK³ + 1) and Λ(ε²K⁻² + ε³K) | The error of the proposition, C g_r^{11/10}, is the one of the paper: ε³K is at most C g^{341/300} |
| V14 | §13.2 | Σγ up to C g²; the parts of S_r(φ) in the blocks are at most C g^{.06} times the standard deviation | Σγ from both sides up to C g^{3/2} (`Sharp.CovSum`); the parts are at most C g^{1/20} (`Sharp.Blocks`) | Weaker, and enough for the law of the iterated logarithm |
| V17 | §1.4 | The uniqueness of the law of X is quoted from Stroock and Varadhan, and (1.8) follows from Itô's formula | The martingale problem has exactly one solution. Existence: a semigroup by the theorem of Hille and Yosida, and Kolmogorov's construction of the paths. Uniqueness and (1.8): uniqueness of the resolvent on test functions (`Process.ParticleKernel`, `Process.ParticleUnique`). The construction uses the library [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) | No stochastic integral is needed |
| V18 | Lemma 6.3, (6.13), Lemma 7.1 | Fourier series on the torus, transferred to the square by reflection; interpolation | A multiscale Poincaré inequality, the H² estimate in a square, cut-offs of step functions, Schur's test and duality (`TK.NormsGradient`, `TK.NormsDual`, `TK.NormsSource`, `TK.Interpolation`) | The triadic norms of V6 allow a direct proof in the square |
| V19 | Lemma 6.5 | Extension to the plane, Plancherel's identity, and an embedding on lines | The jumps of the cell averages on a line are summed over the generations; f is also assumed to be in H¹ (`TK.Lines`) | It fits the norms of V6, and all uses have f in H¹ |
| V21 | Proposition 7.11 | ã is a second derivative at p = 0 in the Bloch variable. Consecutive blocks contribute little, because a product vanishes there to the fourth order | The second moments of the chains are written in physical space (`secondMoment`). Consecutive blocks are bounded by parity and because the operators vanish on constants (`Flow.FourSecond`, `Flow.BlocksShort`) | As in V1 |
| V22 | Proposition 7.10, Steps 4 and 5; Proposition 7.11, Step 5 | Two exact integrals, by the divergence theorem outside a small disk | The first by a derivative in θ and an integration by parts on lines (`Flow.LatticeGreen`), the second in polar coordinates by Frullani's integral (`Flow.LatticeCube`) | The values are the same |
| V23 | Proposition 4.4, Step 4, §7.9 | The contribution of the mean of b is a Fourier series without the frequency zero | A bounded periodic function with mean zero is the bi-Laplacian of a bounded periodic function; then four integrations by parts (`Bg.PeriodicPoisson`, `BC.Dipole`) | The bound C r⁻² is the same |
| V24 | Proposition 8.13, Step 1, (8.10) | By contradiction and compactness: a subsequence of the quotients converges to a harmonic function, whose Fourier coefficients on circles are bounded | Directly: the quotient is within C(N)δ of a smooth function whose Laplacian is of order δ, and the bound of the Fourier coefficients is proved for such functions (`Good.Ring`) | No sequences of drifts, squares and solutions |
| V25 | Proposition 8.8 (ii), (iii) | The bound in H^{3/4} gives a small square on whose boundary the solution is close to its limit; then the maximum principle | The bound in L² and the interior estimate, Proposition 6.7, in a small square around the point (`exit_point`) | The norm of L² does not control lines (V5) |
| V26 | Lemma 8.6 | w₋ is a subsolution, and it is paired with a solution of the dual problem | The inequality is tested with a smooth step function of w₋/ε; Poincaré's inequality and ε → 0 give w₋ = 0 | No solution of the dual problem is needed |
| V27 | Lemma 9.2, §9.1, Steps 2 and 3 | The average of the variance is expanded up to the fourth order, with the bound of the fourth moment of the covariance γ in (9.8) | It is expanded up to the third order, with a bound of the third moment (`Density.OctaveVariance`). The Lean also contains an expansion of the Fourier transform of γ, which is not used (`Density.Spectrum`) | The error is larger by a factor K, and still small enough |
| V28 | Proposition 4.9, §10.4 | The Hölder norm of r𝐞_r by the Calderón–Zygmund estimate and Morrey's inequality | A cut-off, the formula of Cauchy and Pompeiu, which gives a field from its divergence and its curl, and Hölder's inequality (`Bg.FieldHolder`) | No estimate of second derivatives is needed |
| V29 | Lemma 10.2 (ii) for small ηd; Lemma 10.1, (10.4) | Comparison with the solution without a drift, by an energy estimate. A differential inequality for Ψ(t), with an embedding in L⁸ | Explicit radial functions and the chain of disks of the other case (`Density.LowerTube`). The levels are iterated, with the embedding of W^{1,1} in L² (`Density.Truncation`) | One argument serves both cases, and one Sobolev inequality is enough |
| V30 | Lemma 13.2, §13.2, (13.6), (13.7) | H(λ) = log 𝔼[e^{λY}] is differentiated three times. The derivatives are cumulants under a tilted law, and Chebyshev's inequality under this law gives the lower bound | Only the values of H are used, from the Taylor expansion of the exponential (`Bg.LogMgf`). The lower bound follows from an inequality for e^{λY} at every point (`Bg.TiltedTails`) | No derivatives and no tilted law; the bounds are the same up to constants |

## Theorems from the literature

The paper quotes these theorems. The Lean proves what it needs of them, or avoids them.

| Theorem | Place in the paper | The Lean |
|---|---|---|
| Uniqueness of the law of the diffusion (Stroock–Varadhan, Theorem 7.2.1) | §1.4 | Proved for this operator (V17) |
| Hölder continuity of solutions (Gilbarg–Trudinger, Theorem 8.24) | Lemma 6.6 | Proved in the plane: decay of the energy by hole filling, then Campanato's lemma (`Bg.InteriorHolder`) |
| Harnack inequality (Gilbarg–Trudinger, Theorem 8.20) | §§9.2, 10.1, 10.2 | Proved for 𝓛\*w = 0 in the plane: bounds of log w on one circle, and the maximum principle (`Bg.Harnack`) |
| Weak Harnack inequality (Gilbarg–Trudinger, Theorem 8.18) | §§6.1, 10.1 | Avoided in §6.1 (V16). In §10.1 it follows from the Harnack inequality (`Density.SmallHarnack`) |
| Maximum bound (Gilbarg–Trudinger, Theorem 8.16) | §4.6 | Proved by truncation (`Good.SupDrift`) |
| Maximum principle, solvability and continuity up to the boundary (Gilbarg–Trudinger, Theorems 8.1, 8.3 and 8.29) | §§8.3, 8.4 | Avoided (V26); boundary values are always understood in H¹₀ |
| Calderón–Zygmund estimate and Morrey's inequality (Gilbarg–Trudinger, Theorem 9.9) | §10.4 | Avoided (V28) |
| Extension by zero (Grisvard, Corollary 1.4.4.5) | §§6.1, 8.2, 13.3 | Proved in squares (`TK.GridChange`). Avoided in Lipschitz domains by estimates near the boundary (V5, V11, V12) |
| Regularity in Lipschitz domains by translations (Savaré) | §8.2 | The same idea, in the form of an estimate in a boundary layer (`Bg.TranslationCore`, `Bg.LipLayer`) |
| Hoeffding's inequality | §§5.1, 12.6, 13.1 | Proved from Mathlib's bounds for sub-Gaussian variables (`Bg.ColoredHoeffding`) |
| Inequality of Marcinkiewicz and Zygmund | §9.2 | Rosenthal's inequality, from the library [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) (`Bg.ColoredMoments`) |

## Smaller differences

- **Lemma 11.9, Step 1.** The paper writes the mean of the residual as the Laplacian of a periodic field. The Lean compares the test function with its average over a period cell (`Residual.Mean`).
- **(12.31).** The paper cuts a large square into its largest tiles, and then cuts the bad ones again. The Lean cuts it at once into the smallest tiles (`Excess.Preliminary`).
- **Lemma 13.1, Step 2.** The paper sums over the edges of the tiles. The Lean applies the divergence theorem in every tile (`Sharp.Test.CorrectedSum`).

Not listed are differences of encoding and notation, of the measurability arguments, of the order of the steps, of the splitting into lemmas, and of constants which change nothing.

## How this list was made

The numbered results of the paper were compared with their formal statements clause by clause. The proofs were compared by their main steps, and some of them only by their intermediate statements. So a smaller difference inside a proof can be missing here. The comparison was made by AI agents, and it is not part of what Lean checks. It does not affect the main theorems: that the Lean proves them does not depend on this list.
