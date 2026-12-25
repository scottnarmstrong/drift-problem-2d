# Compared with dimensions larger than two

[Overview](../README.md) · [The argument](naive-rg.md) · [The proof, step by step](1-gauge.md)

The same question in dimensions $d\geq3$ is the subject of our paper with B. Fehrman and A. Loher,

> S. Armstrong, A. Bou-Rabee, B. Fehrman, T. Kuusi and A. Loher, *Quantitative homogenization of a diffusion in a small isotropic drift in dimensions larger than two* ([paper and Lean formalization](https://github.com/scottnarmstrong/drift-lean)).

The rigorous theory of small isotropic drifts begins with two earlier papers, which prove that at large scales the particle behaves like a Brownian motion:

- J. Bricmont and A. Kupiainen, *Random walks in asymmetric random environments* ([Comm. Math. Phys. 1991](https://doi.org/10.1007/BF02102067)), for random walks on the lattice;
- A.-S. Sznitman and O. Zeitouni, *An invariance principle for isotropic diffusions in random environment* ([Invent. Math. 2006](https://doi.org/10.1007/s00222-005-0477-5)), for diffusions.

Both are inductions on the scale for the process: they follow quantities such as its transition probabilities and its exit distributions from one scale to the next. Two features of the induction of Sznitman and Zeitouni reappear in our paper for $d\geq3$. The scales grow faster than geometrically, and a region where the estimates fail is treated a fixed number of scales later, when it is
small compared with the current scale.

## What is the same

Our two papers, for $d\geq3$ and for $d=2$, renormalize the equation, and not the process. They multiply it by a density, so that it is in divergence form up to a small residual drift. They measure the distance of the new coefficients from a constant by coarse-grained matrices, and prove by induction on the scale that the residual and the excess are small.

## What is different

Average a small random drift with a finite range of dependence over a distance which is $\ell$ times as large. By independence it becomes smaller by the factor $\ell^{-d/2}$. In the units of the larger scale a drift is multiplied by $\ell$. So its strength relative to the diffusion changes by the factor

$$\ell^{1-d/2} .$$

For $d\geq3$ this is a negative power of $\ell$. If $\ell$ is large, it compensates for every constant which the proof loses. So a rough bound at one scale gives a better bound at the next scale, and it is not necessary to know how the drift changes.

For $d=2$ the factor is one. Averaging gains nothing. Whether the drift becomes weaker is decided by the next order, and this has to be computed. This is why the [renormalization group argument](naive-rg.md) is part of the proof in two dimensions, and is not needed above.

| | $d\geq3$ | $d=2$ |
|---|---|---|
| strength of the drift at the scale $r$ | decreases like a power of $r$ | $\hat g_r\approx1/\log r$ |
| diffusivity at the scale $r$ | converges, with an error which is a power of $1/r$ | $\bar{\mathbf a}_r\approx\bar{\mathbf a}(1+2/\log r)$ |
| size of the new residual | a small multiple of the old one | [from the variance](7-residual.md), which the [flow](4-flow.md) determines |
| scales | $r_{n+1}$ is a power of $r_n$, so that $\log\log R$ steps lead to the scale $R$ | the scale doubles, and $\log R$ steps lead to the scale $R$ |
| density | built by successive corrections; it converges to an invariant density | [defined at each length](1-gauge.md) by an equation with a cutoff; no invariant density is known |
| moments of the density | bounded, for one large fixed order | bounded by powers of $\log r$, see [Step 6](6-density.md) |
| a bad region at the scale $r$ | its probability is at most a negative power of $r$; the density is repaired there by solving the adjoint equation in a ball | its probability is at most a power of $1/\log r$; it is [subdivided](7-residual.md) |
| Harnack's inequality | for coefficients which are controlled only outside small holes | by a [projection argument](5-good-squares.md) which works only in the plane |
| error for the Dirichlet problem at the scale $R$ | $R^{-\gamma}$ with some $\gamma\gt0$ | $(\log\log R/\log R)^{1/2}$ |
| assumptions | the diffusion matrix may be random too, and the drift may have correlations of long range | constant diffusion matrix, finite range of dependence |

---

[Overview](../README.md) · [The argument](naive-rg.md) · [The proof, step by step](1-gauge.md)
