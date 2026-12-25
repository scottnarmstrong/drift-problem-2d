# Step 6. The density

[Overview](../README.md) · [← Step 5](5-good-squares.md) · [Step 7 →](7-residual.md)

**In the naive argument** the factors $1+\varphi$ of all scales multiply. The logarithm of the density is then a sum of many small and almost independent terms, and its variance is about

$$2\int_1^rg_t\frac{dt}t=2\log\frac{g_0}{g_r} .$$

This tends to infinity, although only like $\log\log r$. This step proves the corresponding upper bounds for the moments of the density.

## What is hard

- The moments grow like powers of $1/g_r$, that is, like powers of $\log r$. They cannot be part of the induction, because a constant factor would be lost in each step. They have to be derived from the beginning at every scale.
- The increments have to be independent, but the density at the length $r$ depends on the drift everywhere.
- Each increment has a small error. The errors, of size $g_t^{1/2+c}$, are much smaller than the increments, but their sum over the scales diverges.
- In bad squares nothing is known about the increments.

## What the paper does

**One octave.** Let $w$ be a positive solution of the adjoint equation. We test the equation with a function whose gradient lives in the annulus between the radii $t$ and $2t$. The logarithm of the average of $w$ changes from the scale $t$ to the scale $2t$ by

$$-\int\mathbf e\cdot\nabla\varphi_t$$

up to a small error. This is linear in the residual and does not depend on $w$. Its variance is at most $Cg_t$, by [Lemma 3.2](1-gauge.md) and the [flow](4-flow.md).

**Independence.** We take the supremum of the increment over *all* positive solutions in an enlarged annulus with vanishing flux through circles. This number depends only on the drift in the annulus, so that the numbers for distant annuli are independent. By [Harnack's inequality](5-good-squares.md) the supremum is
hardly larger than the increment of any one solution.

**The mean.** Since the errors cannot be summed, the mean of the increment has to be found in another way. Because the increments of all solutions are almost equal, we may compute it for one solution. We take the density at a much larger length. Its law does not change under
translations, and therefore the averages of its logarithm over two annuli have the same expectation. The mean of the increment is zero up to a very small error.

Suppose that $\mathcal S(R)$ holds, and that $P$ is large enough for the given order of the moments.

**Proposition 4.8.** Let $|x-y|\leq r$, where $r\leq\max(\eta^{-1},g_R^5R)$. Take the supremum of the ratio $w(x)/w(y)$ over all positive solutions in a disk of radius $3r$. Its moment of order $p$ is at most $Cg_r^{-Cp^2}$.

**Proposition 4.9.** For $r\leq2R$ the moments of $\rho_r$, $\rho_r^{-1}$, $k_r$ and $r\mathbf e_r$ are at most $g_r^{-B}$, where $B$ depends on the order of the moment and on the law of the drift.

These bounds are used in the bad squares. A bad square has a probability of at most $g_r^{cP}$, and in it we lose at most $g_r^{-B}$. Since $B$ does not depend on $P$, we can choose $P$ so large that the bad squares do not matter.

## Where to read more

- Paper: Subsection 2.6 for the heuristics, Subsection 4.4 for the outline, Sections 9 and 10 for the proofs.
- Lean: [`Statements/Density/Main.lean`](../lean/PlanarDrift/Statements/Density/Main.lean).

---

[← Step 5](5-good-squares.md) · [Overview](../README.md) · [Step 7 →](7-residual.md)
