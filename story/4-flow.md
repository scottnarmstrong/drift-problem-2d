# Step 4. The flow

[Overview](../README.md) · [← Step 3](3-small-scales.md) · [Step 5 →](5-good-squares.md)

**In the naive argument** screening and new noise gave the equation $r\frac{d\hat g_r}{dr}=-\hat g_r^2$, and the traps and the swirls cancelled in the diffusivity. This step proves both, with error terms.

## What is hard

- The equation is of fourth order in the drift. The terms of second order are larger, and the terms of all higher orders have to be summed.
- An expansion around the Laplacian is useless when $g_0\log r$ is not small. The expansion has to start from a length $s$ close to $r$, where the operator is known only through the induction statement.
- The error in each step has to be smaller than $g_r^2$ by a power of $g_r$. Otherwise the errors add up to more than the main term.

## What the paper does

**One resolvent as a function of another.** Let $\mathsf P_r=(1+r^2\mathcal L)^{-1}$. The numbers $\bar{\mathbf a}_r$ and $Q_r$ are defined in terms of $\mathsf P_r$. With $\theta=(s/r)^2$,

$$\mathsf P_r=\theta\mathsf P_s\big(1-(1-\theta)\mathsf P_s\big)^{-1} .$$

We choose $s$ of order $g_r^{1/3}r$. By the induction statement at the length $s$, the resolvent $\mathsf P_s$ is that of $-\bar{\mathbf a}_s\Delta$ plus a sum of small local operators $\mathsf D_z$, one for each square of
side $s$. This is where homogenization enters. The operators $\mathsf D_z$ take the place of the random drift in the naive argument. They have the size $g_r^{1/2}$, they annihilate constants, and they are independent for distant squares. (The rare large ones are cut off.)

**The four pairings.** We expand in powers of the $\mathsf D_z$. Consecutive factors are joined by the gradient of a Green function, of size $1/|x|$ at the distance $x$. The integral of $1/|x|^2$ over the distances between $s$ and $r$ is a multiple of $\log(r/s)$. So a term with two long arrows between the same two places gives a logarithm. The mean of the $\mathsf D_z$ is absorbed into the operator around which we expand. So the expectation of a product of factors
vanishes unless each factor has another one near it. Two or three factors therefore give no logarithm. Four factors give one if they form two pairs at a long distance. There are four such pairings which do not vanish by symmetry.

![The four pairings](../figures/pairings.svg)

*The covariance of the drift seen at the length r. Each chain is a term of the expansion; the arrows are gradients of Green functions, and the
dashed lines join factors at the same place. The numbers are the weights. The first two are the new noise, and the last two are the screening. The sum is −1.*

The terms with five or more factors are of order $g_r^{5/2}\cdot\frac rs$, which is smaller than $g_r^2$ because $s$ is not too small. In the derivative of $\bar{\mathbf a}_r$ the terms with two factors contribute $g_r(s/r)^2$, which is about $g_r^{5/3}$. This is larger than $g_r^2$, but it can still be summed over
the scales, because $s$ is not too close to $r$. The exponent $1/3$ is a compromise between the two requirements.

**Proposition 4.3 (Flow).** If $\mathcal S(R)$ holds, then for $2g_r^{-1/3}\leq r\leq g_R^{-1/4}R$

$$\Big|r\frac{d\hat g_r}{dr}+\hat g_r^2\Big|\leq g_r^{21/10} ,\qquad \Big|r\frac{d\bar{\mathbf a}_r}{dr}\Big|\leq g_r^{8/5} ,$$

where $\hat g_r$ is the running coupling and $g_r$ the solution of the ideal equation. After integration, $1/\hat g_r$ and $1/g_r$ differ by at most $Cg_r^{-9/10}$, and $\bar{\mathbf a}_r$ converges.

### How the cancellation appears

The first correction to the diffusivity comes from two factors, joined by one arrow. If the range of dependence is finite, then the two factors have to lie at the same place. The arrow is short, and at short distances the kernel hardly depends on $r$. So the derivative of $\bar{\mathbf a}_r$ has no term of order $g_r$.

This is the cancellation of the naive argument. If the gradient part and the divergence-free part had different strengths, then the covariance of the drift would have a part which decays only like $1/|x|^2$. The two factors could be far apart, and all distances between $s$ and $r$ would contribute. The result would be the
term $g_T-g_L$ in the derivative of $\log\bar{\mathbf a}_r$, as in the [naive argument](naive-rg.md#two-other-drifts).

### The constant 2 and the displacement

**The constant 2 (Proposition 4.4).** The next order of the diffusivity comes from one pairing, and it is $-2\bar{\mathbf a}_rg_r^2$. In the proof it is hidden behind the larger terms with two factors. These depend on $r$ in a simple way, through $(s/r)^2$ and
$(s/r)^2\log(r/s)$. A combination of the derivatives at the three lengths $r$, $r/2$, $r/4$ with the weights $1,-\frac12,\frac1{16}$ removes both.

**The displacement (Proposition 4.5).** Averaged over the drift, the probability that the particle travels a distance $nr$ in a time of order $r^2$ is at most $Ce^{-cn}$, even for the worst starting point in a square of side $r$. So the gauge at the length $r$ hardly depends on the drift at much larger distances. This gives the independence
which Steps 7 and 8 need.

## Where to read more

- Paper: Subsection 2.3 for the count of the pairings, Subsection 4.2 for the outline, Section 7 for the proof.
- Lean: [`Statements/Flow/Main.lean`](../lean/PlanarDrift/Statements/Flow/Main.lean) (flow and displacement), [`Statements/Flow/Limit.lean`](../lean/PlanarDrift/Statements/Flow/Limit.lean) (the constant 2).

---

[← Step 3](3-small-scales.md) · [Overview](../README.md) · [Step 5 →](5-good-squares.md)
