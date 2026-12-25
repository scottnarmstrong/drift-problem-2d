# Step 5. Solutions in good squares

[Overview](../README.md) · [← Step 4](4-flow.md) · [Step 6 →](6-density.md)

**In the naive argument** we computed with solutions as if the operator were $-\bar{\mathbf a}_r\Delta$ with a small drift. This step justifies it in the squares in which the residual and the excess are small. We call them *good*.

## What is hard

In a good square the flux of every solution is close to $\bar{\mathbf a}_r$ times its gradient, but only in a weak norm: averages over subsquares are controlled, values at points are not. The density may be very large or very small at some points
even in a good square. Two classical results are needed nevertheless, a bound for the Dirichlet problem up to the boundary, and Harnack's inequality for the adjoint equation. The known proofs of the latter depend on the ellipticity of the coefficients.

## What the paper does

Everything in this step is deterministic. Randomness enters only through the question whether a square is good.

**The Dirichlet problem (Proposition 4.6).** In a good square of side $r$, the solutions for $\mathcal L$ and for $-\bar{\mathbf a}_r\Delta$ with the same data, in a Lipschitz domain inside the square, differ by at most $C\delta$ times the norm of the data, where $\delta$ is the size of the residual and the excess. The
difference solves an equation for the Laplacian whose right side is small in a weak norm. The proof needs a little regularity of the gradient up to the boundary of a Lipschitz domain. It comes from comparing the solution with its translates in the variational problem, a method of [Savaré](https://doi.org/10.1006/jfan.1997.3158).

**Harnack's inequality (Proposition 4.7).** If $w$ is a positive solution of $\mathcal L^\ast w=0$ in a good square of side $r$, then in a smaller square

$$\sup\frac w{\rho_r}\leq C\inf\frac w{\rho_r} .$$

So all positive solutions have the irregularities of the density, and only those. The proof uses the plane. Suppose that $w/\rho_r$ is large, equal to $M$, at one point. We compare it with a solution $\zeta_0$ of the same equation which is close to one. By the maximum principle, the connected component of the set where $w/\rho_r$ exceeds $\frac12M\zeta_0$ reaches
the boundary of a larger square. *In the plane, a connected set of diameter one has a projection of length at least a constant onto one of the axes.* So it carries a measure which projects to the length on an interval. The potential of this measure is bounded from above and
from below, and the maximum principle gives $w/\rho_r\geq cM$ in the whole smaller square.

This is one of two places where the dimension two is used in an essential way. The other one is the critical scaling.

## Where to read more

- Paper: Subsection 4.3 for the outline, Section 6 for the interior estimates, Section 8 for the proofs.
- Lean: [`Statements/Good/Dirichlet.lean`](../lean/PlanarDrift/Statements/Good/Dirichlet.lean), [`Statements/Good/Harnack.lean`](../lean/PlanarDrift/Statements/Good/Harnack.lean).

---

[← Step 4](4-flow.md) · [Overview](../README.md) · [Step 6 →](6-density.md)
