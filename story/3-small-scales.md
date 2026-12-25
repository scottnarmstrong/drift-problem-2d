# Step 3. The small scales

[Overview](../README.md) · [← Step 2](2-coarse-grained-matrices.md) · [Step 4 →](4-flow.md)

**In the naive argument** the flow starts at the length one with the coupling $g_0=\eta^2Q/(4\pi)$. This step proves the induction statement for lengths up to a power of $1/\eta$.

## What is done

At lengths much shorter than $1/\eta$ the drift is a small perturbation of the Laplacian, for every realization. The density, the stream function and the residual are given by convergent series in $\eta$. The first
term of the residual is

$$r(1-r^2\Delta)^{-1}(\eta\mathbf b) ,$$

an average of the original drift. It is a sum of contributions of the unit squares, which are bounded and independent for distant squares. So it has the size $\eta$, which is $g_0^{1/2}$ up to a constant, and Gaussian tails by Hoeffding's
inequality. The remainder is of order $(\eta r)^2$ for every realization, and this is smaller than $\eta$ as long as $r\leq\eta^{-1/2}$.

**Proposition 4.2.** The induction statement $\mathcal S(R)$ holds for $R=\eta^{-2/5}$.

The logarithms are not visible yet at these lengths. The coupling changes noticeably only when $\log r$ is comparable to $\eta^{-2}$.

## What is hard

Little, and this is the only easy step. One point matters for the rest: the constant $C_\ast$ of the induction is fixed here and in Steps 7 and 8, in terms of the law of the drift, before $P$ is chosen large and $\eta$ small.

The same section of the paper proves Lemma 3.2, on the covariance of the residual, at every length. The proof is an exact computation. The adjoint of the resolvent of $\mathcal L$ moves the average over the starting point to an average over
the final point.

## Where to read more

- Paper: Subsection 4.1 and Section 5.
- Lean: [`Statements/Elliptic/Small.lean`](../lean/PlanarDrift/Statements/Elliptic/Small.lean).

---

[← Step 2](2-coarse-grained-matrices.md) · [Overview](../README.md) · [Step 4 →](4-flow.md)
