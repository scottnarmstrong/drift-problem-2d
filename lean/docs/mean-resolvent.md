# The mean resolvent without Fourier analysis (route for Lemma 7.5, Lemma 7.6)

[Lean formalization](../README.md) · [Design](design.md)

The weight e^{−κ|z|/K} below is meant for K ≥ ℓ. The Lean statements use e^{−κ|z|/(K+ℓ)}, which is correct for every K.

Notation of §7.3. Λ is a power of log(1/g), κ < c a small universal constant, ε K ≤ g^{1/8}/Λ, G the kernel of (θ − σΔ)⁻¹, θ = K⁻², R° = (1 − γH)⁻¹ = 1 + γG.

**Input on D̄.** D̄ vanishes on constants, commutes with ℤ² and with x ↦ −x (P3), and D̄f is a sum of sources at z with norms at most Λε|f|_z.
**Input on G.** ∇G is odd, |∇ʲG| ≤ C|x|⁻ʲe^{−c|x|/K} (j = 1, 2). For the difference ΔG between two values K ≤ K' ≤ 2K: |∇ΔG| ≤ ΛK⁻²(1 + |x|)e^{−c|x|/K} and |∇²ΔG| ≤ ΛK⁻²e^{−c|x|/K}.

R̄ = R° + γR°D̄R̄ is solved by a Neumann series. Let a function f have |f|_z ≤ W(z)e^{−κ|z|/K}. Then |γR°D̄f|_x is at most Λε times the sum over y of |x − y|⁻¹e^{−c|x−y|/K}W(y)e^{−κ|y|/K}.

| Claim | W | Sum | Factor |
|---|---|---|---|
| second bound of (i) | (1+\|z\|)⁻¹ | ≤ Λ ≤ ΛK W(x) for \|x\| ≤ K | ΛεK |
| odd source, R̄u | (1+\|z\|)⁻² + K⁻¹(1+\|z\|)⁻¹ | ≤ Λ(1+\|x\|)⁻¹ ≤ ΛK W(x) | ΛεK |
| odd source, ΔR̄u | K⁻² | ≤ CK W | ΛεK |
| even source, ΔR̄u, \|x\| ≥ K | K⁻²(1+\|z\|) | use 1+\|y\| ≤ (1+\|x\|) + \|x−y\| and K ≤ \|x\|: ≤ CK W(x) | ΛεK |
| even source, ΔR̄u, \|x\| ≤ K | K⁻²(1+\|z\|) | without cancellation K², too large. F = D̄f is even, so ∫∇G(−y)F(y)dy = 0, and \|∇G(x−y) − ∇G(−y)\| ≤ C\|x\|/(\|x−y\|\|y\|): ≤ C\|x\|K·K⁻². The second order part of the bond, which the subtraction does not see, is at most the sum of \|x−y\|⁻²e^{−c\|x−y\|/K}W(y) ≤ ΛK⁻²(1+\|x\|) + CK⁻¹, and K⁻¹ ≤ K·K⁻²(1+\|x\|) | ΛεK |

The remaining term of ΔR̄ = ΔR° + Δ(γR°)D̄R̄' + γR°D̄ΔR̄ is Δ(γR°)D̄R̄'u.
- Even u: with the same subtraction and |∇²ΔG| ≤ ΛK⁻² it is at most ΛK⁻²|x|·εΣ(1+|y|)⁻¹e^{−κ|y|/K} ≤ ΛεK·K⁻²|x|.
- Odd u: at most ΛK⁻²εΣ(1+|x−y|)W(y) ≤ ΛεK·K⁻²(1 + |x|/K), without a cancellation.

A general source at 0 is the sum of an even and an odd one, so |ΔR̄u|_x ≤ ΛK⁻²(1+|x|)e^{−κ|x|/K}: the third bound of (i) for differences.
Part (ii) holds with the factor εK in place of ε. In Proposition 7.10 this gives Λε⁵K, which is already an error term there (§7.6).

# Second part: short bonds (`Flow.MeanShort`)

This part is the calculation on paper, which treats one, two and more factors T one after the other. The Lean uses the same bounds of the kernels and the same parity, but it does not expand the series: the correction U = γ(R̄ − R) solves U = GT(G + U), and its bound follows by absorption (`Proofs/Flow/MeanShort/Correct.lean`).

Claim: for |x|∞ ≤ ℓ the difference between K' and K of R̄ − R is at most Λ(ε + (εK)³)K⁻², up to constants. The table above gives ΛεK·K⁻², because it uses no more than two derivatives of G. Here |y| stands for 1 + |y|, every sum over y contains a factor e^{−κ|y|/(K+ℓ)}, and Λ absorbs logarithms of K and powers of ℓ.

**Kernel.** |∇ⁿG| ≤ C|y|⁻ⁿ for n = 1, …, 4. For the difference ΔG between K and K' ≤ 2K: |∇ΔG| ≤ ΛK⁻²|y|, |∇²ΔG| ≤ ΛK⁻², |∇ⁿΔG| ≤ ΛK⁻²|y|^{2−n} for n = 3, 4 (`Bg.YukawaDeriv`; for ΔG differentiate ∫e^{−θt} heat t dt in θ).

**Sources.** A source with integral zero gains one derivative of G. T x_j is odd, so its integral is zero. This and the parity of the sums over y are all the cancellations that are used.

**Bonds at a distance** (|y| > 8ℓ). A datum is a linear function Σ c_j(y)x_j plus a remainder, up to constants. The remainder is a datum with a norm of at most the last entry.

| Datum | c_j(y) | remainder |
|---|---|---|
| R(y)u, u general | \|y\|⁻¹ | \|y\|⁻² |
| R(y)u, ∫u = 0 | \|y\|⁻² | \|y\|⁻³ |
| ΔR(y)u, u general | K⁻²\|y\| | K⁻² |
| ΔR(y)u, ∫u = 0 | K⁻² | K⁻²\|y\|⁻¹ |

So T applied to such a datum is c_j(y)·Tx_j, a source with integral zero and norm ε|c_j(y)|, plus a source with norm ε times the remainder.

**Parity.** By (P3) a source u and its reflection give functions on the plane which are reflections of each other. So for even u the function Ru, and every term of the series, is an even function on the plane; for odd u it is odd. Every source is the sum of an even and an odd one.
- *Even u.* Let F = Σ_y f_y be even. Then F(w) = ½Σ_y(f_y(w) + f_y(−w)), and ∇F(w) = ½Σ_y(∇f_y(w) − ∇f_y(−w)), which is at most |w| sup|∇²f_y| on the segment from −w to w. Use this for |y| > 2|w| + 8ℓ, and ∇f_y itself for the other y.
- *Odd u.* The sources at y and at −y have opposite integrals. So the parts with the integrals ∫ρ_y may be combined in pairs: ∫ρ_y·(k(x−y) − k(x+y)) gains |y| times one derivative of the kernel k, for |y| small compared with |x|; for the kernel ∇ΔG for all y.

**One factor T.** X = γΣ_y R(x−y) T R(y).
1. *Fixed K.* Even or general u: osc X(x)u ≤ Λε|x|⁻¹: Σ_y ε(|y|⁻¹|x−y|⁻² + |y|⁻²|x−y|⁻¹). Odd u: osc X(x)u ≤ Λε|x|⁻²: Σ_y ε(|y|⁻²|x−y|⁻² + |y|⁻³ …), with the pairs y, −y for the remainder.
2. *Differences.* ΔX = γΣ_y ΔR(x−y) T R'(y) + γΣ_y R(x−y) T ΔR(y) + (Δγ)…. **Even u: osc ΔX(x)u ≤ ΛεK⁻²|x|.** First sum, |y| > 2|x|: |x|·εK⁻²(|y|⁻¹|y|⁻¹ + |y|⁻²); |y| ≤ 2|x|: εK⁻²(|y|⁻¹ + |x||y|⁻²). Second sum, |y| > 2|x|: |x|·εK⁻²(|y||y|⁻³ + |y|⁻²); |y| ≤ 2|x|: εK⁻²(|y||x−y|⁻² + |x−y|⁻¹). All these sums are at most ΛεK⁻²|x|. **Odd u: osc ΔX(x)u ≤ ΛεK⁻².** First sum: εK⁻²(|y|⁻² + |y|·|y|⁻³), the remainder in pairs. Second sum: εK⁻²(|x−y|⁻² + |y|⁻¹|x−y|⁻¹).

For |x| ≤ ℓ this is ΛεK⁻².

**Two factors T**, X₂ = γΣ_y R(x−y) T X(y), only for |x|∞ ≤ ℓ, and only with the bound Λε²K·K⁻² ≤ ΛεK⁻². Here T X(y)u is a general source.
- Even u, with two derivatives of the kernel: Σ_y K⁻²·ε²|y|⁻¹ and Σ_y |y|⁻²·ε²K⁻²|y|.
- Odd u, with one derivative: Σ_y K⁻²|y|·ε²|y|⁻² and Σ_y |y|⁻¹·ε²K⁻².

**Three and more**: R̄ − R − X − X₂ = (γRT)³R̄. Each factor γRT gains ΛεK in the norms of the table of the first part, for a fixed K and for the difference. So for |x|∞ ≤ ℓ the difference is at most Λ(εK)³K⁻².

An alternative for all orders at once: the Fourier series Σ_x e^{−ip·x}R(x) = r(p)û(p)e^{ip·y} + Ĝ_p with r = γ/(θ + σ|p|²) and Ĝ_p bounded for |p_i| ≤ π, uniformly in K, as in Lemma 7.5 of the paper. It gives the bound without the term (εK)³, but needs complex fibers.

