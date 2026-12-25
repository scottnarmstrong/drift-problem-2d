# Design

[Lean formalization](../README.md)

The main choices in the definitions, the internal statements and the proofs. The main theorems do not depend on them. See also the [differences from the paper](differences.md), the [order of the constants](constants.md) and the [mean resolvent](mean-resolvent.md).

| No. | Choice | Why |
|---|---|---|
| D1 | **Drifts are points of one Polish space** 𝔅: classes of fields with \|b\| ≤ 1 almost everywhere, in L² with the weight (1+\|x\|)⁻³. A law is a probability measure on 𝔅. The theorems for a general probability space follow at the end by transfer. | Fields are continuous in the drift, suprema over solutions are semicontinuous, conditional laws exist. This settles the measurability that the paper assumes by convention (§1.8) |
| D2 | **No particle in the proofs.** Resolvents in the plane and in bounded open sets, w_U = 1 − P^U1 in place of exit times. The particle is the solution of the martingale problem and enters Theorem B through one bridge theorem. | No proof of Parts I and II needs a path. No stochastic integral |
| D3 | **The plane resolvent** at the length c/η is a contraction; longer lengths by the series of §7.3. ρ_r is the density of Lebesgue measure times P_r. Bounds of ρ_r, 1/ρ_r, k_r for each drift, with constants depending on r and η. | Works for all η and r, without Fredholm theory |
| D4 | **One family of norms, on squares only**: P_s for fields from averages on triadic subsquares, its dual N_s, and ‖f‖ + N_{1/10}(∇f) for H^{9/10}. Dual norms are bounds on pairings. | No Gagliardo norms, no reflection to the torus, no Besov spaces |
| D5 | **Coarse-grained matrices as quadratic forms**: `coarseForm` is an infimum of energies; defect and excess take values in [0,∞]; the flux defect is a polarization. The coefficient field is a pair (ρ, k), its transpose (ρ, −k). | No theorem is needed to define them |
| D6 | **Lipschitz domains only in Proposition 4.6 and Theorem A**, with the L² norm, by a translation lemma (its core is already proved in Lean) and Whitney squares. H^{9/10} in squares. | Theorem A uses L² only |
| D7 | **Mean resolvent** in physical space: `docs/mean-resolvent.md`. **Lengths compared in steps** r ≤ r' ≤ 2r, without derivatives in r. | Shorter, and checked independently |
| D8 | **Classical facts**: Hölder continuity in the plane by hole filling; Harnack's inequality with bounded drift through the gauge of a small disk, one good circle and the maximum principle. | No De Giorgi–Nash–Moser theory and no large library |
| D9 | **Completions**: one conditional kernel per halo; deterministic lemmas speak of "a square with a completion". | A completion exists only almost surely |
| D10 | **Probabilistic statements** in the form "there is a measurable set of drifts with probability at least …, and for every drift in it …". | Avoids measurability of suprema that nobody uses |
| D11 | **Libraries for proofs only**: CoarseGraining (H² estimate in a square, sums of independent variables) in `Bridge/`, MarkovProcess (semigroup and paths) in `Proofs/Process/`. Some files adapt code from [drift-lean](https://github.com/scottnarmstrong/drift-lean), [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean), [CoarseDeGiorgi](https://github.com/scottnarmstrong/CoarseDeGiorgi) and unpublished projects; their first lines say so. | Same versions of Lean and Mathlib |

