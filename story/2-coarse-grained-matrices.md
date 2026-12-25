# Step 2. Coarse-grained matrices and the induction statement

[Overview](../README.md) · [← Step 1](1-gauge.md) · [Step 3 →](3-small-scales.md)

**In the naive argument** we said that the operator at the scale $r$ "looks like" $-\bar{\mathbf a}_r\Delta$ with a small drift. This step says what that means, in a
form which can be proved by induction.

## What is hard

After [Step 1](1-gauge.md) the operator is $-\nabla\cdot\mathbf a_r\nabla$ up to a small drift, with $\mathbf a_r=\rho_r\mathrm I-k_rJ$. The density $\rho_r$ is not bounded above, and not bounded below by a positive number,
uniformly in $r$. The usual theory of elliptic equations uses such bounds in every estimate. Also, the coefficients themselves are not close to a constant at any scale. Only their effect on solutions is,
and only after averaging.

## What the paper does

**Coarse-grained matrices.** For a square $V$ and two vectors $p,q$, minimize

$$\frac1{|V|}\int_V\frac1\rho|G-\mathbf aF|^2$$

over all gradients $F$ which have the boundary data of the affine function $p\cdot x$, and all divergence-free fields $G$ which have the flux of the constant field $q$ through the boundary. The minimum is a quadratic form in
$(p,q)$. Up to the term $2p\cdot q$ it is given by a $4\times4$ matrix, the coarse-grained matrix of the square.

The minimum is zero if there is a solution in $V$ with the affine boundary values $p\cdot x$ and the constant flux $q$. For the operator $-\sigma\Delta$ this is the case if $q=\sigma p$. For the
field $\mathbf a$, the minimum with $q=\sigma p$ says how far the square is from behaving like $\sigma$. We divide it by $\sigma$, maximize it over the unit vectors $p$, for $\mathbf a$ and for the transposed field, and take the square root. This is the *defect* of the square. The *excess* $\mathcal E$ collects the defects of
all subsquares, with weights.

What makes this quantity right for the problem:

- *Control of all solutions.* For every solution $v$ in $V$, the average of the vector field $(\mathbf a-\sigma)\nabla v$ has a length of at most $\sigma^{1/2}$ times the defect times the square root of the average energy of $v$. No bound for the coefficients enters.
- *Subadditivity.* The matrix of a large square is at most the average of the matrices of its parts. This is the starting point of every renormalization argument in [this theory](https://doi.org/10.1007/978-3-030-15545-2).
- *Geometry.* For a constant matrix it is a function of the [hyperbolic distance](naive-rg.md#the-same-argument-in-the-hyperbolic-plane) from $\sigma$. It treats the density and the stream function
  in the same way.

**The induction statement.** The statement $\mathcal S(R)$ says that, for all lengths $r$ from $1$ to $R$ and all squares of side $r$,

- (R) the residual $r\mathbf e_r$ has the size $g_r^{1/2}$ in mean square, and Gaussian tails on this scale, down to a probability of $g_r^{2P}$;
- (E) the excess of $\mathbf a_r$ relative to $\bar{\mathbf a}_r$ is at most $`C_\ast(Pg_r)^{1/2}\log g_r^{-1}`$, outside an event of probability $g_r^P$.

Here $P$ is a large fixed number. The constant $C_\ast$ in both bounds is the same at every scale. **Theorem 4.1** says that $\mathcal S(R)$ holds for every $R$.

**Why the induction can close.** Let $\beta_r$ be the size of the residual and $\mathcal E_r$ that of the excess. To prove the statement at a length $r$ between $R$ and $2R$, we use it at a length $s$ which is shorter than $r$ by a power of $g_r$. Apart from rare events, the result is

$$\beta_r\leq Cg_s^{1/2}+C(\mathcal E_s+\beta_s)^2 ,\qquad \mathcal E_r\leq\tfrac12\mathcal E_s+C\beta_r+C(\mathcal E_s+\beta_s)^2 .$$

The first inequality has no term which is linear in the old residual. The size of the new residual comes from the [flow](4-flow.md) and not from the old bound, so that no constant is lost. The second
inequality is a contraction.

## Where to read more

- Paper: Subsections 3.3 to 3.5, and Section 6 for the estimates which follow from a small excess.
- Lean: [`Defs/Coarse.lean`](../lean/PlanarDrift/Defs/Coarse.lean), [`Defs/Induction.lean`](../lean/PlanarDrift/Defs/Induction.lean), [`Statements/Elliptic`](../lean/PlanarDrift/Statements/Elliptic).
- The coarse-grained matrices come from quantitative homogenization: S. Armstrong and T. Kuusi, *Renormalization group and elliptic homogenization in high contrast* ([Invent. Math. 2025](https://doi.org/10.1007/s00222-025-01370-9)), and S. Armstrong, A. Bou-Rabee and T. Kuusi,
  *Superdiffusion and anomalous regularization in self-similar random incompressible flows* ([arXiv:2601.22142](https://arxiv.org/abs/2601.22142)).

---

[← Step 1](1-gauge.md) · [Overview](../README.md) · [Step 3 →](3-small-scales.md)
