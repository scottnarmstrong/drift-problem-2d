# Order of the constants

[Lean formalization](../README.md)

One order for the whole proof.

The order is that of the quantifiers in the statements. The order in which a definition such as `coupling η Q r` or `Induction μ Q η Cst P R` lists its arguments has no meaning.

1. **Universal**: test functions, thresholds δ₀ of Sections 6 and 8, exponents, orders of moments (at most 4 n₀ with n₀ > 1536; 6/ε with ε = 1/1000).
2. **Law**: Q and the constants C, c of Proposition 4.3, Proposition 4.5, Proposition 4.8, Proposition 4.10, Proposition 4.11; the exponents B(p) of Proposition 4.9 and Corollary 10.5; the thresholds P₀(p). **None of them depends on C_\* or P.**
3. **C_\*** ≥ 1, from the constants of step 2 and Proposition 4.2 (4.9).
4. **P** ≥ P₀. P₀ depends on the law and does not depend on C_\*. The proofs require P ≥ 94 (Section 7), P > 5.8 (§9.2), P > 40 (Section 11), P/1536 − P/n₀ ≥ 2 (Section 12). No proof should see these numbers: one lemma chooses P.
5. **η₀**(P, C_\*, law). It never depends on R or r.
6. **η** ≤ η₀, then **R**, then **r**, s, ℓ, the square, the point.
7. Functions of g_r, P and C_\*: N, δ, h, K, τ; Λ = C(P, C_\*, law)(log g⁻¹)^k with a universal k.
8. The **drift**, last. Exceptions, all intended: the bounds of ρ_r, k_r for each drift hold with constants of r and η that are uniform in the drift.

| Statement | Order |
|---|---|
| Proposition 4.2 | ∃ C, η₀ (law) ∀ η ≤ η₀ ∀ P ≥ 1 ∀ C_\* ≥ C |
| Proposition 4.3, Proposition 4.5, Proposition 4.10, Proposition 4.11 | ∃ C, c, P₀ (law) ∀ C_\* ≥ 1 ∀ P ≥ P₀ ∃ η₀ ∀ η ≤ η₀ ∀ R with 𝒮(R) … |
| Proposition 4.8, Proposition 4.9, Corollary 10.5 | ∀ order p ∃ C, B, P₀ (law) ∀ C_\*, P ≥ P₀ ∃ η₀ … |
| Proposition 11.11 | ∃ k (law) ∀ C_\*, P ≥ P₀ ∃ C(P, C_\*), η₀ … |
| Proposition 4.6 | ∀ U ∃ δ₀, C ∀ good square; no probability |
| Proposition 4.7, Theorem 8.9, the propositions of Section 12 | ∃ δ₀, C, c universal |
| Theorem 4.1 | ∃ C_\*, P₀ (law) ∀ P ≥ P₀ ∃ η₀ ∀ η ≤ η₀ ∀ R ≥ 1 |
| Theorem A | ∃ η₀, ā(·) (law) ∀ U, ε ∃ C ∀ η ≤ η₀ ∀ R ≥ 2 ∃ event ∀ f, h |
| Theorem B | ∃ η₀, C (law) ∀ η ≤ η₀ ∀ r ≥ 1 |

The printed statements leave "P large" and "η small" to a convention. In Lean both are written out.
