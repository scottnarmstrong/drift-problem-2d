# Step 8. The excess at the next scale

[Overview](../README.md) · [← Step 7](7-residual.md) · [Step 9 →](9-theorems.md)

**In the naive argument** we homogenized the coefficients which one step had produced. In the proof this is done by renormalization of the coarse-grained matrices. This step renews the second clause of the [induction statement](2-coarse-grained-matrices.md).

## What is hard

Between the lengths $s$ and $r$ a new part of the drift has been turned into coefficients, and the excess increases by an amount of order $g_r^{1/2}$. This happens in every step, and the sum over the scales diverges. So the excess has to become smaller in every step for another reason. The defects of the small squares are not negative, and they do not become smaller by averaging. And
by the time the small squares are used, the gauge has changed.

## What the paper does

**Change of gauge.** The excess of small squares is known for the coefficients $\mathbf a_s$, and it is needed for $\mathbf a_r$. In a good square the quotient $\rho_r/\rho_s$ is close to one, and so is the change of the stream function to a constant. The bound passes from one gauge to the other.

**Signed defects average out.** Instead of the defect we use the *flux defect*, which has a sign: the difference between the average flux and $\bar{\mathbf a}_r$ times the average gradient, for the solution with affine boundary values. It is additive over the parts of a square, up to quadratic errors. To first order it depends on the gauge only through the averages of $\rho_r-1$ and of the stream function $k_r$ over the square. After these are subtracted, its mean is almost zero, by the choice of $\bar{\mathbf a}_s$,
and the values for distant squares are almost independent. So the average over the $g_r^{-2}$ small squares is much smaller than $g_r^{1/2}$. What does not average out are the averages of $\rho_r-1$ and of $k_r$ over the large square. They are boundary integrals of the new residual, which [Step 7](7-residual.md) has estimated.

**Contraction.** A solution in the large square is close to a harmonic function, and at small scales a harmonic function is close to an affine one. Therefore the defect of the large square is a small multiple of the defects of the small ones, plus the flux defects in between. This removes the logarithm in the bound for the excess.

**Proposition 4.11.** Assume $\mathcal S(R)$ with $R\geq\eta^{-2/5}$. For $R\leq r\leq2R$, every square of side $r$ and every $T\geq0$,

$$\mathbb P\big[\mathcal E_r\gt C(1+T)g_r^{1/2}\big]\leq Ce^{-cT^2}+2g_r^{P+1} ,$$

and the constants do not depend on the constants $C_\ast$ and $P$ of the induction.

This is the renormalization step which S. Armstrong, A. Bou-Rabee and T. Kuusi [developed for divergence-free drifts](https://arxiv.org/abs/2601.22142). There the density is constant, and the diffusivity grows. Here it is applied to a field which contains both parts of the drift.

## Where to read more

- Paper: Subsection 4.5 for the outline, Section 12 for the proof.
- Lean: [`Statements/Excess/Main.lean`](../lean/PlanarDrift/Statements/Excess/Main.lean), [`Statements/Excess/Contraction.lean`](../lean/PlanarDrift/Statements/Excess/Contraction.lean).

---

[← Step 7](7-residual.md) · [Overview](../README.md) · [Step 9 →](9-theorems.md)
