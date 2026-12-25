# The renormalization group argument, without rigor

[Overview](../README.md) · **The argument** · [The proof, step by step](1-gauge.md)

This page predicts the constants of the theorem by a computation which a physicist would accept. It uses the equation
and its coefficients, and not the diffusion process. The [paper](../paper/drift-2d.pdf) contains it in Section 1.3, with the exact [gauge](1-gauge.md) in place of the first-order step below, and in Section 2.

We look at

$$\mathcal L=-\Delta+\eta\mathbf b\cdot\nabla$$

in the plane. The drift $\mathbf b$ is random, isotropic in law, and independent at distances larger than one, and $\eta$ is small.

## What does the equation look like at a large scale?

The average of $\eta\mathbf b$ over a square of side $r$ has a size of order $\eta/r$, by the central limit theorem. In units in which
the square has side one, a drift is multiplied by $r$ and the Laplacian does not change. So the drift has the size $\eta$ at
every scale. The dimension two is critical: at this level of precision nothing decides whether the drift grows or decays.

We guess that at the scale $r$ the operator looks like

$$-\bar{\mathbf a}_r\Delta+\mathbf e_r\cdot\nabla ,$$

where $\bar{\mathbf a}_r$ is a number and $\mathbf e_r$ is a small random drift which varies at the scale $r$. The strength of this drift is one
number $Q_r$: the integral of the covariance of $\mathbf e_r$ is $\eta^2Q_r$ times the identity. What matters is the strength of the drift
relative to the diffusion. We measure it by the *coupling*

$$\hat g_r=\frac{\eta^2Q_r}{4\pi\bar{\mathbf a}_r^2} .$$

How do $\bar{\mathbf a}_r$ and $\hat g_r$ depend on $r$?

## One step

Suppose that we know the operator at a length $s$. We write $\sigma=\bar{\mathbf a}_s$, and we divide the drift into two parts,

$$-\sigma\Delta+(\mathbf v+\mathbf w)\cdot\nabla .$$

The field $\mathbf v$ varies at the scales between $s$ and a larger length $r$, and $\mathbf w$ varies at larger scales. We want to eliminate $\mathbf v$.

**The drift becomes a coefficient.** We split $\mathbf v$ into a gradient and a divergence-free field,

$$\mathbf v=-\sigma(\nabla\varphi+J\nabla\kappa) ,$$

where $J$ is the rotation by a quarter turn, and multiply the operator by $1+\varphi$. To first order,

$$(1+\varphi)(-\sigma\Delta+\mathbf v\cdot\nabla)u=-\nabla\cdot(\mathbf a\nabla u) ,\qquad \mathbf a=\sigma\big((1+\varphi)\mathrm I-\kappa J\big) .$$

The drift has disappeared. Its gradient part has become a fluctuation of the conductivity, and its divergence-free part
a skew-symmetric matrix.

![The gradient part and the divergence-free part of a random drift](../figures/traps-and-swirls.png)

*The two parts of one random drift. The arrows show how the particle is pushed. Left: the gradient part drives it to the
maxima of φ, which are traps. Right: the divergence-free part moves it along the level lines of κ.*

**The effect on the diffusivity.** Next we homogenize the field $\mathbf a$. To second order the result is

$$\bar{\mathbf a}_r=\sigma\Big(1-\tfrac12\mathbb E[\varphi^2]+\tfrac12\mathbb E[\kappa^2]\Big) .$$

A fluctuation of the conductivity lowers the effective diffusivity, and a skew-symmetric part raises it.

**The two parts are equally strong.** The functions $-\sigma\Delta\varphi$ and $-\sigma\Delta\kappa$ are the divergence and the curl of $\mathbf v$. To measure the strength of the divergence and of the curl of a drift $\mathbf e$, we test them with a function $\psi$ which varies at a much larger scale than $\mathbf e$. Up to the sign, this gives

$$\int\mathbf e\cdot\nabla\psi\qquad\text{and}\qquad\int\mathbf e\cdot J\nabla\psi .$$

If the drift has a finite range of dependence, then only the integral of its covariance matters for the variances of these two numbers. By isotropy it is a multiple of the identity, so it does not see the rotation $J$, and the two variances are equal. To leading order this gives

$$\mathbb E[\varphi^2]\approx\mathbb E[\kappa^2]\approx2\hat g_s\log\frac rs ,$$

and **the two effects cancel**.

![Effective diffusivity of the two parts and of the whole drift](../figures/cancellation.svg)

*A numerical experiment on a periodic grid with a drift that is not small. For each length r the program solves the equations for the density and the stream
function, without an expansion, and then computes the homogenized matrix. Each part of the drift alone changes the diffusivity by
a large amount. Together they leave it almost unchanged. Mean of 64 samples; the bands are two standard errors.*

**The drift becomes weaker.** The slow drift $\mathbf w$ is multiplied by a density as well, and this has two effects.

- *Screening.* The slow drift changes the density. The average of this change times $\mathbf v$ points against $\mathbf w$, and what
  remains of the slow drift is $(1-\hat g_s\log\frac rs)\mathbf w$. Its variance changes by the factor $1-2\hat g_s\log\frac rs$.
- *New noise.* The product $\varphi J\nabla\kappa$ of a trap and a swirl varies at the scales between $s$ and $r$, but it also has a component at
  large scales. This component is a new random drift, and it increases the variance by the factor $1+\hat g_s\log\frac rs$.

Together, $Q_r=Q_s(1-\hat g_s\log\frac rs)$. Since the diffusivity has not changed,

$$r\frac{d\hat g_r}{dr}=-\hat g_r^2 .$$

The solution with the initial value $g_0=\eta^2Q/(4\pi)$ at $r=1$, where $Q$ is the strength of $\mathbf b$, is

$$g_r=\Big(\frac1{g_0}+\log r\Big)^{-1} .$$

When the scale doubles, the inverse coupling grows by $\log2$. This number depends neither on $\eta$ nor on the law of the drift. After
many steps the initial value is forgotten, and $\hat g_r\approx g_r\approx1/\log r$.

## Two other drifts

The equality of the two parts was used only for the cancellation. If their couplings are $g_L$ (gradient part) and $g_T$ (divergence-free
part), then the same step gives

$$r\frac{d}{dr}\log\bar{\mathbf a}_r=g_T-g_L ,\qquad r\frac{d g_L}{dr}=-g_Lg_T ,\qquad r\frac{d g_T}{dr}=g_Lg_T-2g_T^2 .$$

| drift | diffusivity | coupling |
|---|---|---|
| a gradient | decreases like a power of $r$: subdiffusion | constant |
| divergence free | grows like $(\log r)^{1/2}$: superdiffusion | $1/(2\log r)$ |
| equal parts | converges | $1/\log r$ |

These are the equations of the physics literature: [Fisher 1984](https://doi.org/10.1103/PhysRevA.30.960), [Fisher, Friedan, Qiu, Shenker and Shenker 1985](https://doi.org/10.1103/PhysRevA.31.3841), and [Bouchaud and Georges 1990](https://doi.org/10.1016/0370-1573%2890%2990099-N), equation (4.45), at one loop.

In the first two cases the invariant measure is explicit, and much more has been proved. For the curl of a smoothed Gaussian free field, [Cannizzaro, Haunschmid-Sibitz and Toninelli](https://doi.org/10.1214/22-AOP1589) proved the predicted growth of the annealed second moment of the displacement,
up to factors of lower order, and [Chatzigeorgiou, Morfe, Otto and Wang](https://arxiv.org/abs/2212.14244) without these factors. In the annealed second moment one averages over the trajectories and over the drift. We proved a [quenched superdiffusive central limit theorem](https://doi.org/10.1007/s00222-026-01455-z) for divergence-free drifts with such critical correlations, and treated [correlations which decay more slowly](https://arxiv.org/abs/2601.22142). For the gradient of a log-correlated Gaussian potential, we found the [anomalous scaling limit](https://arxiv.org/abs/2610.12335), with the predicted exponent. The third case is the one of this repository.

## The next order

In every step the diffusivity still changes by a multiple of $\hat g_r^2$. This is summable over the scales, because
the integral of $g_t^2 dt/t$ from $r$ to infinity is $g_r$. So $\bar{\mathbf a}_r$ has a limit $\bar{\mathbf a}$, and the multiple tells us how fast the limit is reached.

To find it, let the drift be concentrated in two small spots, at the points $A$ and $B$, where its integrals are $\mathbf p$ and $\mathbf q$. They are random,
independent and centered, and we choose the units so that their covariance is the identity matrix. Let $F=\nabla G(A-B)$, where $G$ is the Green function of $-\sigma\Delta$, so that

$$F=-\frac{x}{2\pi\sigma|x|^2} ,\qquad x=A-B .$$

Let $f$ be the solution in the absence of the spots. In their presence each spot acts like a point source, and the two sources $c_A$ and $c_B$ solve

$$c_A=\mathbf p\cdot\nabla f(A)-(\mathbf p\cdot F)c_B ,\qquad c_B=\mathbf q\cdot\nabla f(B)+(\mathbf q\cdot F)c_A .$$

These are two equations with two unknowns. If we expand it in $F$ and then take expectations, it gives both the $-1$ in the equation for $\hat g_r$ and the $-2$ in the equation for the diffusivity.

**Seen from far away**, the pair acts like one spot with the drift

$$\frac{(1+\mathbf q\cdot F)\mathbf p+(1-\mathbf p\cdot F)\mathbf q}{1+(\mathbf p\cdot F)(\mathbf q\cdot F)} .$$

At the next order the numerator increases the expected square of this vector by $2|F|^2$: this is the new noise. The denominator
decreases it by $4|F|^2$: this is the screening. The ratio of the two is the same as above, and the sum over all pairs of spots gives $-\hat g_r^2$ again.

**The mean of a source is not zero.** The influence goes from $B$ to $A$, back to $B$ and again to $A$. The average of $c_A$ is
$|F|^2F\cdot\nabla f(B)$ to leading order. Since $F$ is odd, only the change of $\nabla f$ from $A$ to $B$ matters. The sum over the
positions of $B$ is a multiple of $\Delta f(A)$, which is a change of the diffusivity:

$$r\frac{d\bar{\mathbf a}_r}{dr}=-\frac{(\eta^2Q_r)^2}{8\pi^2\bar{\mathbf a}_r^3}=-2\bar{\mathbf a}_r\hat g_r^2 .$$

Therefore

$$\bar{\mathbf a}_r-\bar{\mathbf a}\approx2\bar{\mathbf a} g_r\approx\frac{2\bar{\mathbf a}}{\log r} .$$

If $r^2$ is a time $t$, then this is the mean square displacement $4\bar{\mathbf a}t(1+4/\log t)$ which [Bouchaud and Georges](https://doi.org/10.1016/0370-1573%2890%2990099-N) predicted, equation (4.47). **Theorem B proves it** for the average over the drift, at a random time with an exponential law and the mean $t$.

![The inverse coupling and the correction to the diffusivity](../figures/flow.svg)

*The ideal flow for three initial values. Left: the inverse coupling grows with slope one in log r. Right: twice the coupling,
which is the relative distance of the diffusivity from its limit. The dashed curves are universal.*

## Second moment and variance

The number $2$ belongs to the *annealed* second moment, in which one averages over the trajectories and over the drift. This contains more than the spread of the particle. In a given drift the particle also has a mean displacement, which is $-\eta r^2$ times the average of the drift as the particle sees it up to the scale $r$.
At this scale the drift is a noise of strength $Q_r$, and its average is taken with the kernel of $(1-r^2\bar{\mathbf a}_r\Delta)^{-1}$. So the square of the mean displacement is on average

$$2\eta^2Q_r\int_{\mathbb R^2}\frac{r^4}{(1+r^2\bar{\mathbf a}_r|\xi|^2)^2}\frac{d\xi}{(2\pi)^2}=\frac{\eta^2Q_rr^2}{2\pi\bar{\mathbf a}_r}=2\bar{\mathbf a}_r\hat g_rr^2 .$$

This has the same order as the correction above. The rest is the variance of the position in a given drift, averaged over the drift. At the scale $r$ it is close to

$$4r^2\bar{\mathbf a}\Big(1+\frac{2}{\log r}\Big)-\frac{2\bar{\mathbf a}r^2}{\log r}=4r^2\bar{\mathbf a}\Big(1+\frac{3}{2\log r}\Big) .$$

Diffusion is this spread, and for it the number is $3/2$. The paper proves this in Proposition 7.14. The number $3/2$ belongs to the exponential time. At a fixed time $t$ the same computation, with the prediction of Bouchaud and Georges for the second moment, gives
$4-2\log2$ in place of $4$ in the correction $4/\log t$.

## The same argument in the hyperbolic plane

This is a way to see the cancellation without a computation.

**A matrix is a point.** After the multiplication by the density, the coefficients at a place $x$ are the matrix $\rho(x)\mathrm I-k(x)J$. It consists of two numbers: the conductivity $\rho\gt0$ and the stream function $k$. We draw it as the point of a half plane with the horizontal coordinate $k$ and the height
$\rho$. One point belongs to one place $x$, and the whole coefficient field becomes a cloud of points. Without a drift all of them are at the same point, the identity matrix.

**The right distance.** Densities are multiplied from scale to scale, so $\rho=\frac12$ and $\rho=2$ should be equally far from $\rho=1$. The flux of a gradient $p$ is $\rho(p-\frac k\rho Jp)$, so a change of $k$ has to be compared with $\rho$. This leads to the length $\sqrt{d\rho^2+dk^2}/\rho$ of a small change, and the half plane with this length is the *hyperbolic plane*.
It is also the right distance for homogenization. Three operations on the coefficients at all places at once have a simple effect on the homogenized matrix, namely the same operation: to multiply by a positive constant, to add a constant to $k$, and to invert the matrices, which exchanges gradients and fluxes
(the duality of [Keller](https://doi.org/10.1063/1.1704146) and Dykhne; see Chapters 3 and 4 of [Milton's book](https://doi.org/10.1017/CBO9780511613357)). In the half plane they are $z\mapsto cz$, $z\mapsto z+c$ and $z\mapsto-1/z$ for $z=k+i\rho$, and together they generate all rotations and translations of the hyperbolic plane.

**A round cloud keeps its center.** Suppose that the law of the coefficient field does not change if we rotate the matrices at all places at once about some point of the hyperbolic plane. Then the homogenized matrix does not change either, and the only invariant point is the center. So the homogenized matrix is the center of the cloud, however large the cloud is.

**The drift makes a round cloud.** One step of the argument applies a small random motion of the hyperbolic plane to the matrix at each place. The gradient part of the drift changes $\rho$, and this is a motion up or down. The divergence-free part changes $k$, and this is a motion to the left or to the right. Each part alone makes a cloud which is stretched in one direction, and
the homogenized matrix moves. If the two parts are equally strong, then no direction is preferred. This is the cancellation.

![The coefficients of the two parts of a drift and of the whole drift, in the hyperbolic plane](../figures/disks.png)

*The same numerical experiment as on the [first page](../README.md), at the length r = 32. The hyperbolic plane is drawn as a disk. Each blue point is the coefficient matrix at one of 1500 places, the cross is the identity matrix, and the orange point is the homogenized matrix. The gray circles have the hyperbolic
distances 1, 2 and 3 from the identity, and the edge of the disk is infinitely far away. Left: the gradient part of the drift alone. The matrices are nearly on a vertical line, and the homogenized matrix moves down to 0.51. Middle: the divergence-free part alone. The density is one everywhere. In this
geometry the line ρ = 1 bends upwards, and the homogenized matrix moves up to 1.63. Right: the whole drift. The cloud is round, and the homogenized matrix stays at 0.98.*

**The coarse-grained matrices measure this distance.** The proof rests on them. Relative to a number $\sigma$ they assign to the matrix $\alpha\mathrm I-kJ$ a *defect* $\mathcal E_0$, which is a function of the hyperbolic distance $d$ of $k+i\alpha$ and $i\sigma$:

$$\mathcal E_0^2=\frac{(\alpha-\sigma)^2+k^2}{\alpha\sigma}=4\sinh^2\frac d2 .$$

If the steps were independent and isotropic, then the coefficient at a given point would perform a Brownian motion in the hyperbolic plane, up to the time
$2\log(g_0/g_r)$. This time tends to infinity. The cloud grows beyond every bound, and at a given place the conductivity tends to zero, although its mean is one. The homogenized matrix converges nevertheless, because
the two effects cancel in every step. That the coefficients are not bounded is the main difficulty of the proof.

## What is missing

This computation is not a proof. The [overview](../README.md#why-this-is-not-a-proof) lists four reasons: the words "looks like" have no meaning yet, no constant may be lost in a step, the effect is of fourth order in the drift, and bad regions occur at every scale. The [nine steps](1-gauge.md)
of the proof deal with them. In [dimensions larger than two](higher-dimensions.md) the second and the third of these difficulties are absent.
