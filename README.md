# Diffusion in a small random drift in two dimensions

[![Build and verify](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-problem-2d/actions/workflows/comparator.yml)

**Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi**

This repository contains the paper

> *Quantitative homogenization of a diffusion in a small random drift in two dimensions* ([PDF](paper/drift-2d.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![The density of particles in a random drift, its range, and the effective diffusivity](figures/spreading.gif)

*A numerical experiment with one random drift. The particles start evenly distributed and move for a time of order r². Left: their density. The drift has collected them in some places (orange) and driven them away from others (blue).
Right: the range of the density and the effective diffusivity, as the length r grows. At r = 32 the density varies by a factor of more than 30, even without the most extreme tenth of the places, and the effective diffusivity has changed by two percent. This page explains why.*

## The problem

A particle diffuses in the plane and is pushed by a weak random force. The equation is

$$\mathcal L u=-\Delta u+\eta\mathbf b\cdot\nabla u .$$

The drift $\mathbf b$ is a bounded random vector field which does not change in time. It is stationary, its law is isotropic, its values at distances larger than one are independent, and the integral of its covariance is positive. It is
neither a gradient nor divergence free, so no invariant measure is known. The number $\eta$ is small.

Does the drift matter at large scales? In three dimensions and higher it averages out, as [Bricmont and Kupiainen 1991](https://doi.org/10.1007/BF02102067) proved for random walks and [Sznitman and Zeitouni 2006](https://doi.org/10.1007/s00222-005-0477-5) for diffusions. In one dimension it grows and [traps the particle](https://doi.org/10.1137/1127028). Two dimensions are critical: to first
approximation the drift has the same strength at every scale, and the answer depends on corrections which are logarithmic in the scale. Physicists predicted these
corrections by the renormalization group ([Fisher 1984](https://doi.org/10.1103/PhysRevA.30.960), [Bouchaud and Georges 1990](https://doi.org/10.1016/0370-1573%2890%2990099-N)). We prove the prediction.

- **Theorem A (homogenization).** At large scales $\mathcal L$ behaves like $-\bar{\mathbf a}\Delta$, where $\bar{\mathbf a}$ is a positive number. For almost every realization of the drift, the solutions of the Dirichlet problem for the two operators in a domain of size $R$ differ by at most
  $C(\log\log R/\log R)^{1/2}$ times the norm of the data, for all $R$ above a random scale. At a single scale the factor $\log\log R$ is not needed, with probability close to one.
- **Theorem B (the flow).** Let $\bar{\mathbf a}_r$ be the diffusivity at the scale $r$: the mean square displacement of the particle after an independent exponential time with mean $r^2$, averaged over the trajectories and over the drift, is $4r^2\bar{\mathbf a}_r$. Let $\hat g_r$ be the
  strength of the drift at this scale, measured by its variance and relative to the diffusivity. As $r\to\infty$,

$$\hat g_r\log r\to1 \qquad\text{and}\qquad (\bar{\mathbf a}_r-\bar{\mathbf a})\log r\to2\bar{\mathbf a} .$$

The numbers $1$ and $2$ do not depend on the law of the drift. The second one belongs to the annealed second moment of the displacement. For the variance of the position in a given drift, averaged over the drift, the number is $3/2$ in place of $2$ (Proposition 7.14 of the paper):
see [Second moment and variance](story/naive-rg.md#second-moment-and-variance).

- **Theorem C (sharpness).** The double logarithm in Theorem A cannot be removed. Take the boundary values $h(x)=x_1$ and $f=0$, for which the limit is $\bar u=x_1$. Then for almost every realization of the drift

$$\limsup_{R\to\infty}\Big(\frac{\log R}{\log\log R}\Big)^{1/2}\lVert u_R-x_1\rVert_{L^2(U)}=\frac{\sqrt{8\pi}}{\lambda_1(U)} ,$$

where $\lambda_1(U)$ is the first eigenvalue of $-\Delta$ in the domain $U$ with zero boundary values. This constant does not depend on the law of the drift either: it comes from Theorem B and the law of the iterated logarithm.

## The argument, without rigor

Suppose that at a length $s$ the equation looks like $-\sigma\Delta+(\mathbf v+\mathbf w)\cdot\nabla$, with a number $\sigma=\bar{\mathbf a}_s$. The drift $\mathbf v$ varies at the scales between $s$ and a larger length $r$, and
$\mathbf w$ varies at larger scales. We want to eliminate $\mathbf v$.

**1. The drift becomes a coefficient.** Split $\mathbf v=-\sigma(\nabla\varphi+J\nabla\kappa)$ into a gradient and a divergence-free field, where $J$ is the rotation by a quarter turn. Multiply the
equation by $1+\varphi$. To first order $\mathbf v$ disappears, and the Laplacian becomes $-\nabla\cdot\mathbf a\nabla$ with the coefficients

$$\mathbf a=\sigma\big((1+\varphi)\mathrm I-\kappa J\big) .$$

The paper begins with the exact form of this step, the [gauge](story/1-gauge.md).

![The gradient part and the divergence-free part of a random drift](figures/traps-and-swirls.png)

*The arrows show how the drift pushes the particle. Left: the gradient part pushes it into traps, where φ is large (orange). Right: the divergence-free part moves it along the level lines of κ.*

**2. Two effects cancel.** Homogenize $\mathbf a$. The traps lower the diffusivity by $\frac12\mathbb E[\varphi^2]$, and the swirls raise it by $\frac12\mathbb E[\kappa^2]$, in units of $\sigma$. For an isotropic drift with
a finite range of dependence the two parts are equally strong at large scales, because the integral of the covariance is a multiple of the identity. So the diffusivity does not change to leading order.

![Effective diffusivity of the two parts and of the whole drift](figures/cancellation.svg)

*A numerical experiment: each part of the drift alone changes the diffusivity by a large amount, and both together hardly at all.*

There is a geometric reason for this cancellation. The coefficients at one place are given by two numbers, the density and the stream function, so they are a point in a half plane. With the right distance, which is that of the hyperbolic plane, the two parts of the drift move this point on average by the same amount, in
perpendicular directions, and [no direction is preferred](story/naive-rg.md#the-same-argument-in-the-hyperbolic-plane).

**3. The drift becomes weaker.** The slow drift $\mathbf w$ was multiplied by a density as well. The density responds to $\mathbf w$, and the response weakens $\mathbf w$. This is the *screening*. It changes the variance by the factor $1-2\hat g_s\log\frac rs$. Also, the product of a trap and a
swirl has a component at large scales, which is a *new noise*. It changes the variance by the factor $1+\hat g_s\log\frac rs$. Together,

$$r\frac{d\hat g_r}{dr}=-\hat g_r^2 .$$

The solution of this equation is $g_r=(g_0^{-1}+\log r)^{-1}$. At large scales it is close to $1/\log r$, whatever the initial value is.

**4. The next order.** The cancellation in the diffusivity is not perfect. Two small spots of drift, which influence each other back and forth, give $r\frac{d}{dr}\bar{\mathbf a}_r=-2\bar{\mathbf a}_r\hat g_r^2$. The integral of $\hat g_t^2 dt/t$ from $r$ to infinity is about $1/\log r$. So the
diffusivity converges, and its distance from the limit is about $2\bar{\mathbf a}/\log r$.

The page [**The renormalization group argument**](story/naive-rg.md) carries out these computations.

## Why this is not a proof

- **"Looks like" has no meaning yet.** The densities of all scales multiply. The logarithm of the product has a variance of about $2\log(g_0/g_r)$, which tends to infinity. So the coefficients at the scale $r$ are not close to a constant, and not even bounded.
- **There is no room for error.** In higher dimensions the drift decreases by a power of the scale, and the proof may lose a constant factor at each step. Here one step gains only a factor $1-g_r$, and any constant lost in each step ruins the argument.
- **The effect is of higher order.** The equation for $\hat g_r$ comes from terms of fourth order in the drift. The terms of second order are much larger.
- **Bad regions cannot be avoided.** We can bound the probability of a region with a strong drift only by a power of $1/\log r$. So we have to expect such regions at every scale.

## How it becomes a proof

The [coarse-graining theory](https://doi.org/10.1007/s00222-025-01370-9) of S. Armstrong and T. Kuusi is well suited to this situation. It describes the operator in a square by a *coarse-grained matrix*. This matrix measures how far the square is from having a solution with the boundary values $p\cdot x$ and the boundary flux $q$, for all vectors $p$ and $q$. No bounds for the coefficients are needed.
With these matrices, "the operator looks like $-\sigma\Delta$ in this square" becomes a precise statement, which can be proved by induction on the scale. It allows us to replace the coefficients by a number, up to a small error. Two exact identities do the rest of the work. The first one turns the drift
into coefficients at every length, and the second one expresses the resolvent of the operator at one length by that at a shorter length.

| In the argument | In the proof |
|---|---|
| multiply by $1+\varphi$ | an exact identity at every length, the [gauge](story/1-gauge.md): a density $\rho_r$, a stream function $k_r$, and a small remaining drift, the *residual* |
| the operator "looks like" $-\sigma\Delta$ | the [coarse-grained matrices](story/2-coarse-grained-matrices.md) of all squares are close to that of $\sigma$; the distance is the *excess* |
| traps and swirls cancel | the derivative of $\bar{\mathbf a}_r$ has [no term of the order](story/4-flow.md#how-the-cancellation-appears) $g_r$ |
| new noise and screening | [four pairings](story/4-flow.md) in the expansion of a resolvent, with the weights $(2-1)+(-1-1)=-1$ |
| the strength of the slow drift | the covariance of the residual, which is known [exactly](story/1-gauge.md) in terms of $\hat g_r$ |
| repeat | an induction on the scale, with [constants which do not grow](story/2-coarse-grained-matrices.md) |

The induction statement says that at each length the residual and the excess have the size $g_r^{1/2}$, the excess up to a logarithm. One step assumes this up to the length $R$ and proves it up to the length $2R$. The size of the
new residual is not deduced from the size of the old one. It comes from the variance of the residual, and the variance follows from the equation for $\hat g_r$. So the heuristic computation is used inside the induction, and this is why no constant is lost.

![One step of the induction](figures/induction.svg)

## The proof, step by step

Each page explains what is hard about the step, what the paper does, and where to read more.

| Step | | What it does |
|---|---|---|
| 1 | [The gauge](story/1-gauge.md) | puts the equation in divergence form at every length, by an exact identity |
| 2 | [Coarse-grained matrices and the induction statement](story/2-coarse-grained-matrices.md) | says what "looks like" means, and what is proved at every scale |
| 3 | [The small scales](story/3-small-scales.md) | starts the induction |
| 4 | [The flow](story/4-flow.md) | proves the equation for $\hat g_r$, the convergence of $\bar{\mathbf a}_r$, and the constant $2$ |
| 5 | [Solutions in good squares](story/5-good-squares.md) | the Dirichlet problem, and a Harnack inequality without ellipticity |
| 6 | [The density](story/6-density.md) | bounds the moments of $\rho_r$ by powers of $\log r$, from the beginning at every scale |
| 7 | [The residual at the next scale](story/7-residual.md) | the size of the drift, without the loss of a constant |
| 8 | [The excess at the next scale](story/8-excess.md) | renormalization of the coarse-grained matrices |
| 9 | [The theorems](story/9-theorems.md) | closes the induction and deduces the theorems |

## Dimensions larger than two

In dimensions $d\geq3$ the rigorous theory begins with [Bricmont and Kupiainen](https://doi.org/10.1007/BF02102067) and [Sznitman and Zeitouni](https://doi.org/10.1007/s00222-005-0477-5), who follow the particle from scale to scale. The approach of this repository, which renormalizes the equation, is used for $d\geq3$ in our paper with B. Fehrman and A. Loher, [*Quantitative homogenization of a diffusion in a small isotropic drift in dimensions larger than two*](https://github.com/scottnarmstrong/drift-lean), which has a Lean formalization too. The strategy there is similar: a density, a small residual, coarse-grained matrices, and an
induction on the scale. The difference is in the step from one scale to the next. Averaging over a distance which is $\ell$ times as large changes the relative strength of the drift by the factor $\ell^{1-d/2}$. For $d\geq3$ this absorbs every constant which is lost. For $d=2$ it is one, and the next order has to be computed.
The page [**Compared with dimensions larger than two**](story/higher-dimensions.md) shows what else changes.

## The formalization

Theorems A, B and C are proved in Lean 4, together with everything they use. So are the estimate at a single scale (equation (1.3) of the paper) and Proposition 7.14 on the variance. The library has about 192,000 lines in 1,260 files. It contains no `sorry` and uses only the three standard axioms of Lean. The existence and uniqueness of the diffusion, the elliptic regularity theory and the
probability which the paper takes from the literature are proved as well, here or in the libraries on which this one builds.

One does not have to read the library to know what is proved. A single file of about 580 lines, which uses nothing but [Mathlib](https://github.com/leanprover-community/mathlib4), states the three theorems and the estimate (1.3) with all definitions. A separate program checks that the library proves exactly these statements, with Lean's kernel and with two independent ones. GitHub repeats the build and these checks whenever
the code changes; the badges at the top show the result.

The page [**Lean formalization**](lean/README.md) contains the statements, the correspondence with the paper, the differences, and the instructions for checking. The formal proof has the architecture of the paper, but it is not a translation line by line. For example, the paper uses Fourier analysis to expand the resolvent, and the Lean does not. The [major differences](lean/docs/differences.md) are listed and explained.

## What is in this repository

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/drift-2d.pdf) and LaTeX |
| [`story/`](story) | the argument and the nine steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |
| [`formalization.yaml`](formalization.yaml) | data about the formalization: the models used, the review, the statements |

## Use of AI

The high-level proof outline, and the idea to make it rigorous using the [coarse-graining theory](https://doi.org/10.1007/s00222-025-01370-9), are due to the authors. The detailed proof was developed, and the paper was written, by AI agents. They started from the method of [Armstrong, Bou-Rabee and Kuusi](https://arxiv.org/abs/2601.22142), from that of the [companion paper](https://github.com/scottnarmstrong/drift-lean), and from a detailed outline which other AI agents had written, and from which the proof departs in several places.
Every statement and every proof was checked by agents other than those which wrote it.

Theorems A, B and C, the estimate (1.3) at a single scale and Proposition 7.14, with everything they use, have been proved in Lean from the standard library Mathlib. The Lean code was also written by AI agents.

## Citation and license

To cite this work, use [`CITATION.cff`](CITATION.cff). The Lean code and the programs are licensed under the [Apache License 2.0](LICENSE). The paper, the texts and the figures are © the authors, who license them under the [Creative Commons Attribution 4.0 International License](paper/LICENSE) (CC BY 4.0).
