# Step 7. The residual at the next scale

[Overview](../README.md) · [← Step 6](6-density.md) · [Step 8 →](8-excess.md)

**In the naive argument** the slow drift $\mathbf w$ at the scale $r$ was assumed to have the size given by its strength $Q_r$. This step proves it, with Gaussian tails. It renews the first clause of the [induction statement](2-coarse-grained-matrices.md).

## What is hard

In [dimensions larger than two](higher-dimensions.md), an average over a larger square makes the drift smaller by a power of the ratio of the scales, and this absorbs every constant. Here the average of the residual over a larger scale, measured in the units of that scale, is as large as before. An estimate of the form
"new bound = constant times old bound" would be useless after a few steps.

## What the paper does

**The size comes from the variance, and the variance from the flow.** We compare the residual at the length $r$ with that at a length $s$ which is shorter by a small power of $g_r$. Up to errors which are products of two small quantities, $\mathbf e_r$ is the average of $\mathbf e_s$ over distances of order $r$.
This is a sum of about $(r/s)^2$ terms which are centered and almost independent. By [Lemma 3.2](1-gauge.md) the integral of the covariance of $\mathbf e_s$, which determines the variance of the sum, is $\eta^2Q_s$. By the [flow](4-flow.md) this is at most $Cg_r$, whatever constant the induction statement had at the length $s$. Bernstein's inequality gives the Gaussian tail.

**Proposition 4.10.** Assume $\mathcal S(R)$ with $R\geq\eta^{-2/5}$. For $R\leq r\leq2R$, every square of side $r$ and every $T\geq0$,

$$\mathbb P\big[\lVert r\mathbf e_r\rVert\gt Tg_r^{1/2}\big]\leq Ce^{-cT^2}+g_r^{3P} ,$$

where the norm is a Hölder norm on the square, in units of $r$. The constants $C$ and $c$ do not depend on the constants $C_\ast$ and $P$ of the induction.

**Why the errors are small.** The error contains the product of the excess and the gradient of the quotient $\rho_r/\rho_s$, which are both small in a good square. The factor excess appears because the equation for the residual is written with the constant $\bar{\mathbf a}_s$, which may be chosen freely. The quotient is close to one if the averages of $\rho_r-1$ are small, and these
averages are the divergence of the residual at the length $r$, the unknown itself. So the unknown appears on both sides of the inequality, on the right with a small factor, and it can be absorbed.

**Bad squares.** With probability at least $1-g_r^{3P}$ there are only few bad squares of side $s$ in a square of side $r$. We subdivide them and use the gauge at a shorter length in the parts. After several subdivisions the [moments](6-density.md) suffice. One inequality for all scales at once controls the sum of these contributions.

## Where to read more

- Paper: Subsection 4.5 for the outline, Section 11 for the proof.
- Lean: [`Statements/Residual/Main.lean`](../lean/PlanarDrift/Statements/Residual/Main.lean).

---

[← Step 6](6-density.md) · [Overview](../README.md) · [Step 8 →](8-excess.md)
