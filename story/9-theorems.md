# Step 9. The theorems

[Overview](../README.md) · [← Step 8](8-excess.md)

**The induction.** Steps 4 to 8 prove that $\mathcal S(R)$ implies $\mathcal S(2R)$, with the same constants. With [Step 3](3-small-scales.md) the statement holds at every scale, for every small $\eta$. This is Theorem 4.1.

![One step of the induction](../figures/induction.svg)

The order of the constants makes this possible. First $C_\ast$ is chosen, in terms of the law of the drift, so large that the bounds of [Step 7](7-residual.md) and [Step 8](8-excess.md) imply the two clauses. This can be done because the constants in these bounds do not depend on $C_\ast$. Then finitely many orders of moments are fixed, which determines the exponents $B$. Then $P$ is chosen
large, and finally $\eta$ small.

## Theorem B: the flow

Since the induction statement holds at every scale, so does the [flow](4-flow.md). Its first bound says that $1/\hat g_r$ and $1/g_r=1/g_0+\log r$ differ by at most $Cg_r^{-9/10}$, so that $\hat g_r/g_r\to1$. Its second bound shows that $\bar{\mathbf a}_r$ has a limit $\bar{\mathbf a}$, and Proposition 4.4 gives the approach to the limit,

$$|\bar{\mathbf a}_r-\bar{\mathbf a}-2\bar{\mathbf a} g_r|\leq Cg_r^{11/10}$$

once $r$ is larger than a power of $1/g_r$. So $(\bar{\mathbf a}_r-\bar{\mathbf a})\log r\to2\bar{\mathbf a}$, as the naive argument predicted.

## Theorem A: homogenization

The theorem holds for almost every realization of the drift, at all scales above a random one. Three steps lead to it.

**One scale.** Steps 7 and 8 bound the residual and the excess in a square of side $r$. The probability that one of them exceeds $T(\log r)^{-1/2}$ is at most $Ce^{-cT^2}$, up to a large negative power of $\log r$.

**All scales.** There are about $\log R$ dyadic scales up to $R$. If $T^2$ is a large multiple of $\log\log r$, then the sum of these probabilities over all dyadic $r$ is finite. So there is a random scale $\mathcal X$ above which every square around the origin is good, with

$$\delta=C\Big(\frac{\log\log r}{\log r}\Big)^{1/2} .$$

The double logarithm is what one expects: the largest of $\log R$ independent Gaussian variables is of order $(\log\log R)^{1/2}$. Theorem C below shows that it cannot be avoided. The probability that $\mathcal X$ exceeds $R$ is at most $C(\log R)^{-100}$.

**The Dirichlet problem.** A bounded Lipschitz domain, scaled by $R$, lies in a square whose side is a multiple of $R$. If $R\geq\mathcal X$, this square is good. Then the solution of the Dirichlet problem differs by at most $C\delta$ from that for $-\bar{\mathbf a}_r\Delta$, by [Step 5](5-good-squares.md). Replacing $\bar{\mathbf a}_r$ by its limit changes the solution by $Cg_r$, which is smaller.

At a single scale $T$ can be a constant. So for every $R$ the error is at most $C(\log R)^{-1/2}$ with probability close to one. This is the size of the residual. A constant drift of this size already changes the solution by this amount, so a better exponent is not to be expected.

## Theorem C: the rate is sharp

Take $f=0$ and the boundary values $x_1$. Then $\bar u=x_1$, and $u_R-x_1$ is the effect of the drift. For almost every realization,

$$\limsup_{R\to\infty}\Big(\frac{\log R}{\log\log R}\Big)^{1/2}\lVert u_R-x_1\rVert_{L^2(U)}=\frac{\sqrt{8\pi}}{\lambda_1(U)} ,$$

where $\lambda_1(U)$ is the first eigenvalue of $-\Delta$ in $U$ with zero boundary values. The proof has three steps.

**The error is an average of the residual.** Test $u_R-x_1$ with $\Delta\phi$ for a smooth function $\phi$, and use the gauge at a length slightly shorter than $R$. The flux defects average out. What remains is the integral of $\phi$ times one component of the residual.

**Its variance is known.** By Theorem B it is close to $4\pi\bar{\mathbf a}^2\lVert\phi\rVert_{L^2}^2/\log R$, whatever the law of the drift is.

**Distant scales are independent.** If $\phi$ vanishes near the origin, then the integral at the scale $R$ depends essentially on the drift in an annulus of radius $R$. For scales which are far apart these annuli are disjoint. The law of the iterated logarithm gives the factor $(2\log\log R)^{1/2}$, and $\sqrt{2}\cdot\sqrt{4\pi}=\sqrt{8\pi}$. The factor $1/\lambda_1(U)$ comes from the choice of the best $\phi$, which is the first eigenfunction.

## Where to read more

- Paper: Subsection 4.6. The deduction of Theorems A and B takes three pages. Theorem C is proved in Section 13.
- Lean: [`Statements/Main.lean`](../lean/PlanarDrift/Statements/Main.lean) (the main theorems), [`Statements/Excess/Theorems.lean`](../lean/PlanarDrift/Statements/Excess/Theorems.lean) (the deduction of Theorems A and B), [`Statements/Sharp/`](../lean/PlanarDrift/Statements/Sharp) (Section 13). The page [Lean formalization](../lean/README.md) explains how the statements and the proofs are checked.

---

[← Step 8](8-excess.md) · [Overview](../README.md)
