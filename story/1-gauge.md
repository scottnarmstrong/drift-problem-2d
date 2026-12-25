# Step 1. The gauge

[Overview](../README.md) · [← The argument](naive-rg.md) · [Step 2 →](2-coarse-grained-matrices.md)

**In the naive argument** we multiplied the operator by $1+\varphi$, and the fast part of the drift became a coefficient, to first order. This
step makes the identity exact, at every length.

## What is hard

To first order the right factor is easy to find. To make the drift disappear completely, we would have to multiply by the density of an
invariant measure, that is, by a positive solution of the adjoint equation. For a drift which is neither a gradient nor divergence free,
no such solution is known, and there may be none with good properties. Above two dimensions one can construct a solution scale by scale, as in
[our paper with B. Fehrman and A. Loher](https://github.com/scottnarmstrong/drift-lean). In two dimensions the errors of this construction decrease too slowly.

## What the paper does

We do not ask for an invariant density. For each length $r$ we solve the adjoint equation with a cutoff at the length $r$:

$$\rho_r+r^2\mathcal L^*\rho_r=1 .$$

This has exactly one bounded solution, and it is positive. From $\rho_r$ we define the averaged drift and its stream function,

$$\mathbf e_r=(1-r^2\Delta)^{-1}(\eta\rho_r\mathbf b) ,\qquad k_r=r^2\mathrm{curl}\ \mathbf e_r .$$

**The gauge identity (Lemma 3.1).** For every smooth function $u$,

$$\rho_r\mathcal L u=-\nabla\cdot(\mathbf a_r\nabla u)+\mathbf e_r\cdot\nabla u ,\qquad \mathbf a_r=\rho_r\mathrm I-k_rJ .$$

The operator, multiplied by the density $\rho_r$, is in divergence form up to the *residual* $\mathbf e_r$. The residual is an average of the weighted
drift over distances of order $r$. In the language of the naive argument, $\rho_r$ and $k_r$ contain the whole history of the variables $\varphi$ and $\kappa$ of all
scales below $r$, and $\mathbf e_r$ is the slow drift which is left.

![The density and the stream function at three lengths](../figures/gauge.png)

*The gauge of one sample at three lengths. At the largest length the density varies by more than two orders of magnitude (the colors go from 1/16 to 16). Where the density is small, so is the current, and the
stream function is nearly constant.*

Two more facts make the gauge useful.

- **The strength of the residual is known exactly (Lemma 3.2).** Theorem B defines the running strength $Q_r$ of the drift in terms of the particle: average $\mathbf b$ over the position of the particle after an exponential time with mean $r^2$, and take the integral of the covariance of this field. The lemma says that
  the integral of the covariance of $\mathbf e_r$ is $\eta^2Q_r\mathrm I$. So whatever the flow says about $Q_r$, it says about the residual.
- **Two gauges can be compared.** Let $s\lt r$, and let $\chi=\rho_r/\rho_s$ and $\kappa=k_r-\chi k_s$. Then

$$\mathbf a_r=\chi\mathbf a_s-\kappa J ,\qquad \mathbf e_r=\mathbf a_s^t\nabla\chi+\chi\mathbf e_s+J\nabla\kappa .$$

This is the step of the naive argument, without an error. Replace $\mathbf a_s$ by the number $\sigma$, and write $\chi=1+\varphi$. Then the first formula gives the coefficients $\sigma(1+\varphi)\mathrm I-\kappa J$, and the second one says that $\chi\mathbf e_s$ is the sum of the fast drift
$-\sigma\nabla\varphi-J\nabla\kappa$ and the slow drift $\mathbf e_r$. (This $\kappa$ is $\sigma$ times the one of the naive argument.) So what has to be justified is that $\mathbf a_s$ may be replaced by a number, and this is the task of the [coarse-grained matrices](2-coarse-grained-matrices.md). Section 1.3 of the paper tells the naive argument in this form from the beginning.

## Where to read more

- Paper: Subsections 3.1 and 3.2. The proof of Lemma 3.1 takes half a page.
- Lean: the definitions are in [`Defs/Gauge.lean`](../lean/PlanarDrift/Defs/Gauge.lean), the identity in [`Statements/Good/Gauge.lean`](../lean/PlanarDrift/Statements/Good/Gauge.lean), the
  covariance in [`Statements/Model/Covariance.lean`](../lean/PlanarDrift/Statements/Model/Covariance.lean).

---

[← The argument](naive-rg.md) · [Overview](../README.md) · [Step 2 →](2-coarse-grained-matrices.md)
