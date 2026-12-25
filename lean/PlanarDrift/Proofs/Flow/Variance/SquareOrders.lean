module

public import PlanarDrift.Proofs.Flow.Variance.SquareOrdersTools
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.Clusters.ChainBound
public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.MeanDot.Main
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.SquareOrders.Stmt`, Step 3 of Proposition 7.14 (§7.10), from `Flow.MeanProduct.Stmt` and
`Flow.IsolatedProduct.Stmt`: the sizes of the terms with `m + m' + 2` corrections. As
`Flow.Orders.proof_of`, `Proofs/Flow/CouplingA/Orders.lean`, for one length. The norm of the form
`𝖡` is at most `ΛK²`, and the factor `K²` cancels the prefactor `K⁻²`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.SquareOrders

open FlowCoup

/-- `squareTerm` with the factor `K⁻²` in the sum. -/
theorem squareTerm_eq {ℓ : ℕ} (μ : Measure Drift) (K : ℝ) (R : Bond ℓ) (D : Drift → Op ℓ)
    (m m' : ℕ) : squareTerm μ K R D m m' = ∑' p : Pos m m',
      (K ^ 2)⁻¹ * chainProduct μ R D (linearHat K R (∫ b, D b ∂μ) 0) p := by
  rw [squareTerm, tsum_mul_left]

/-- The data for one length. -/
theorem exists_data (L : ℕ) : ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧
    ∀ (g σ K A : ℝ) (ℓ : ℕ) (R : Bond ℓ) (D : Drift → Op ℓ) (μ : Measure Drift)
      [IsProbabilityMeasure μ] (Q : ℝ), g ≤ g₀ → IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R →
      IsDriftLaw μ Q → IsCorrection ℓ A D →
      ∃ Ψ Ψ' I, Env (logs C g) (g ^ (49 / 100 : ℝ)) (K ^ 2)⁻¹ K K ℓ A (lawBond μ K R D)
        (lawBond μ K R D) (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)
        (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0) D μ Ψ Ψ' I := by
  obtain ⟨C, g₀, hg₀, h⟩ := exists_env Flow.MeanBond.proof Flow.MeanDot.proof
    (Flow.MeanSum.proof_of Flow.FreeSum.proof) Flow.MeanCorrection.proof L
  refine ⟨C, g₀, hg₀, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  exact h g σ K K A ℓ R R D μ Q hg
    ⟨hr, hr, le_rfl, by linarith only [hr.length_mem.1], hR, hR⟩ hμ hD

/-- The powers of `ε` and `K` for five corrections and more. -/
theorem pow_five_le {e K : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hK : 0 ≤ K) (heK : e * K ≤ 1) {n : ℕ}
    (hn : 3 ≤ n) : e ^ (n + 2) * K ^ (n / 2) ≤ e ^ 5 * K := by
  obtain ⟨j, hj⟩ : ∃ j, n / 2 = j + 1 := ⟨n / 2 - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, n + 2 = 5 + i + j := ⟨n + 2 - 5 - j, by omega⟩
  rw [hj, hi]
  have h1 := pow_le_one₀ (n := i) he he1
  have h2 := pow_le_one₀ (n := j) (mul_nonneg he hK) heK
  calc e ^ (5 + i + j) * K ^ (j + 1) = e ^ 5 * K * (e ^ i * (e * K) ^ j) := by
        rw [mul_pow]; ring
    _ ≤ e ^ 5 * K * (1 * 1) := by gcongr
    _ = _ := by ring

/-- The arithmetic for two corrections. -/
theorem two_arith {N G e K A l : ℝ} (hN : 1 ≤ N) (hG : 0 ≤ G) (he : 0 ≤ e) (hK : 1 ≤ K)
    (hA0 : 0 ≤ A) (hA : A ≤ N * e) (hl0 : 0 ≤ l) (hl : l ≤ N) :
    (K ^ 2)⁻¹ * ((2 * l + 1) ^ 2 *
        ((2 * A * N) ^ 2 * (2 * (G * K ^ 2) * e + G * (e * K ^ 3 + 1)))) ≤
      108 * N ^ 6 * G * (e ^ 2 * (K ^ 2)⁻¹ + e ^ 3 * K) := by
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hK0 : 0 < K := by linarith only [hK]
  have h1 : 2 * l + 1 ≤ 3 * N := by linarith only [hl, hN]
  have h2 : e * K ^ 2 ≤ e * K ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) he
  have h3 : 2 * (G * K ^ 2) * e + G * (e * K ^ 3 + 1) ≤ G * (3 * (e * K ^ 3) + 3) := by
    have := mul_le_mul_of_nonneg_left h2 hG
    linarith only [this, hG]
  calc (K ^ 2)⁻¹ * ((2 * l + 1) ^ 2 *
          ((2 * A * N) ^ 2 * (2 * (G * K ^ 2) * e + G * (e * K ^ 3 + 1))))
      ≤ (K ^ 2)⁻¹ * ((3 * N) ^ 2 * ((2 * (N * e) * N) ^ 2 * (G * (3 * (e * K ^ 3) + 3)))) := by
        gcongr
    _ = _ := by field_simp; ring

end PlanarDrift.SquareOrders

namespace PlanarDrift

open FlowCoup SquareOrders in
/-- The sizes of the terms, §7.10. -/
theorem Flow.SquareOrders.proof_of (HP : Flow.MeanProduct.Stmt) (HI : Flow.IsolatedProduct.Stmt) :
    Flow.SquareOrders.Stmt := by
  intro L
  obtain ⟨C₀, g₁, hg₁, hE⟩ := exists_data L
  obtain ⟨C₁, g₂, hg₂, HP⟩ := HP L
  have H := Flow.ChainBound.proof
  choose c hc using fun q : ℕ × ℕ =>
    absLe_cluster Flow.ClusterSum.proof (κ := 1 / 10) (by norm_num) q.1 q.2
  obtain ⟨a, ha⟩ := absLe_all Flow.ClusterAll.proof (κ := 1 / 10) (by norm_num)
  have lN := LogBd.logs C₀
  have lG := LogBd.logs C₁
  have l2 := LogBd.const (a := 2) zero_le_two
  have hF1 : LogBd fun g => 108 * logs C₀ g ^ 6 * logs C₁ g :=
    ((LogBd.const (by norm_num)).mul (lN.pow 6)).mul lG
  have hF2 : LogBd fun g => ∑ q ∈ Finset.range 38 ×ˢ Finset.range 38,
      2 * logs C₁ g * (2 * logs C₀ g ^ 2) ^ (q.1 + q.2 + 2) * (c q * logs C₀ g ^ c q) :=
    LogBd.sum _ fun q _ => ((l2.mul lG).mul ((l2.mul (lN.pow 2)).pow _)).mul
      ((LogBd.const (Nat.cast_nonneg _)).mul (lN.pow _))
  have hF3 : LogBd fun g => (2 * logs C₁ g + 1) * (2 * logs C₀ g ^ 2) * (a * logs C₀ g ^ a) :=
    (((l2.mul lG).add (.const zero_le_one)).mul (l2.mul (lN.pow 2))).mul
      ((LogBd.const (Nat.cast_nonneg _)).mul (lN.pow _))
  obtain ⟨C, hC⟩ := (hF1.add hF2).add hF3
  obtain ⟨_, hF1⟩ := hF1
  obtain ⟨_, hF2⟩ := hF2
  obtain ⟨_, hF3⟩ := hF3
  refine ⟨C, min g₁ g₂, lt_min hg₁ hg₂, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  have hg0 := hr.g_mem
  obtain ⟨Ψ, Ψ', I, E⟩ := hE g σ K A ℓ R D μ Q (hg.trans (min_le_left _ _)) hr hR hμ hD
  have hT := (Flow.MeanCorrection.proof μ Q hμ ℓ A D E.one_le_side hD).1.2
  have HP := HP g σ K A ℓ R _ (hg.trans (min_le_right _ _)) hr hR hT
  have hB (x : Fin 2 → ℤ) : ∃ F : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ,
      (∀ u u', F u u' = bondProduct (lawBond μ K R D) (lawBond μ K R D) x u u') ∧
        ‖F‖ ≤ logs C₁ g * K ^ 2 := (HP x).1
  have bC := (hC g hg0).2
  have p1 := (hF1 g hg0).1
  have p2 := (hF2 g hg0).1
  have p3 := (hF3 g hg0).1
  have hG : 0 ≤ logs C₁ g := logs_nonneg hg0.1 hg0.2.le
  have hC0 : 0 ≤ logs C g := logs_nonneg hg0.1 hg0.2.le
  have hN1 := E.one_le_N
  have hN : 0 ≤ logs C₀ g := zero_le_one.trans hN1
  have he := E.e_pos.le
  have hA := E.cor.nonneg
  have hAe := E.size_le
  have hK1 := E.one_le_K
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hℓ := E.side_le
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hbound {m m' : ℕ} (p : Pos m m') := abs_chainProduct_le H E p (hB (p.2 0))
  have hzero {m m' : ℕ} (p : Pos m m') := chainProduct_eq_zero
    (h := linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0) HI hμ E.one_le_side hD p (hB (p.2 0))
  set Rm := lawBond μ K R D
  set w := linearHat K Rm (∫ b, D b ∂μ) 0
  set N := logs C₀ g
  set G := logs C₁ g
  set e := g ^ (49 / 100 : ℝ)
  -- one summand
  have hterm {m m' : ℕ} (p : Pos m m') : |(K ^ 2)⁻¹ * chainProduct μ Rm D w p| ≤
      2 * G * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 2) *
        (bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.fst *
          bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) p.2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (K ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (hbound p) (by positivity)).trans (le_of_eq ?_)
    generalize bondProd _ p.fst * bondProd _ p.2 = W
    calc _ = (K ^ 2)⁻¹ * K ^ 2 * (2 * G * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 2) * W) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_pos hK0 2).ne', one_mul]
  have hfront (n : ℕ) : 0 ≤ 2 * G * (2 * A) ^ n * N ^ n := by positivity
  have hsize (n : ℕ) : 2 * G * (2 * A) ^ n * N ^ n ≤ 2 * G * (2 * N ^ 2) ^ n * e ^ n := by
    calc 2 * G * (2 * A) ^ n * N ^ n ≤ 2 * G * (2 * (N * e)) ^ n * N ^ n := by gcongr
      _ = 2 * G * ((2 * (N * e)) * N) ^ n := by rw [mul_pow (2 * (N * e)) N]; ring
      _ = 2 * G * ((2 * N ^ 2) * e) ^ n := by ring_nf
      _ = _ := by rw [mul_pow (2 * N ^ 2) e]; ring
  have cl (m m' : ℕ) (hm : m ∈ Finset.range 38) (hm' : m' ∈ Finset.range 38) :
      |squareTerm μ K Rm D m m'| ≤ logs C g * (e ^ (m + m' + 2) * K ^ ((m + m') / 2)) := by
    rw [squareTerm_eq]
    refine (hc (m, m') ℓ K _ _ hK1 E.one_le_side (hfront (m + m' + 2))
      (fun p hp => by rw [hzero p (not_and_or.1 hp), mul_zero])
      fun p => hterm p).abs_tsum_le.trans ?_
    have h2 := Finset.single_le_sum (f := fun q : ℕ × ℕ => 2 * G * (2 * N ^ 2) ^ (q.1 + q.2 + 2) *
      (c q * N ^ c q)) (fun q _ => by positivity) (Finset.mk_mem_product hm hm')
    simp only at h2
    calc 2 * G * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 2) *
          (c (m, m') * (ℓ : ℝ) ^ c (m, m') * K ^ ((m + m') / 2))
        ≤ 2 * G * (2 * N ^ 2) ^ (m + m' + 2) * e ^ (m + m' + 2) *
          (c (m, m') * N ^ c (m, m') * K ^ ((m + m') / 2)) := by
          refine mul_le_mul (hsize _) ?_ (by positivity) (by positivity)
          gcongr
      _ = 2 * G * (2 * N ^ 2) ^ (m + m' + 2) * (c (m, m') * N ^ c (m, m')) *
          (e ^ (m + m' + 2) * K ^ ((m + m') / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h2, bC, p1, p3]) (by positivity)
  refine ⟨?_, fun m m' hm => ?_, fun m m' hm => ?_, fun m m' => ⟨?_, fun h3 h38 => ?_⟩⟩
  · have h1 := abs_two_le H HI E hμ hD hB (κ := K ^ 2 / (4 * Real.pi * σ))
      (r := G * (e * K ^ 3 + 1)) (by positivity) fun x u u' hx => (HP x).2 u u' hx
    have h2 : squareTerm μ K Rm D 0 0 - leadingStrength μ D / (4 * Real.pi * σ) =
        (K ^ 2)⁻¹ * (∑' p : Pos 0 0, chainProduct μ Rm D w p -
          K ^ 2 / (4 * Real.pi * σ) * leadingStrength μ D) := by
      rw [squareTerm, mul_sub]
      congr 1
      field_simp
    rw [h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (K ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      ((two_arith hN1 hG he hK1 hA hAe hℓ0 hℓ).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [bC, p2, p3]) (by positivity)
  · have h1 := cl m m' (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    rw [hm] at h1
    norm_num at h1
    exact h1
  · have h1 := cl m m' (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    rw [hm] at h1
    norm_num at h1
    rwa [mul_assoc]
  · rw [squareTerm_eq]
    refine (ha m m' ℓ K _ _ hK1 E.one_le_side (hfront (m + m' + 2))
      (fun p hp => by rw [hzero p (Or.inr hp), mul_zero])
      fun p => hterm p).abs_tsum_le.trans ?_
    have h2 : 2 * G ≤ (2 * G + 1) ^ (m + m' + 2) :=
      (le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (by linarith only [hG]) (by omega))
    calc 2 * G * (2 * A) ^ (m + m' + 2) * N ^ (m + m' + 2) *
          (a * (ℓ : ℝ) ^ a * K) ^ (m + m' + 2)
        ≤ 2 * G * (2 * N ^ 2) ^ (m + m' + 2) * e ^ (m + m' + 2) *
          (a * N ^ a * K) ^ (m + m' + 2) := by
          refine mul_le_mul (hsize _) ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (2 * G + 1) ^ (m + m' + 2) * (2 * N ^ 2) ^ (m + m' + 2) * e ^ (m + m' + 2) *
          (a * N ^ a * K) ^ (m + m' + 2) := by gcongr
      _ = ((2 * G + 1) * (2 * N ^ 2) * (a * N ^ a) * e * K) ^ (m + m' + 2) := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; ring
      _ ≤ _ := by
          have h3 : (2 * G + 1) * (2 * N ^ 2) * (a * N ^ a) ≤ logs C g := by
            linarith only [bC, p1, p2]
          gcongr
  · refine (cl m m' (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_five_le he E.e_le hK0.le E.eK_le h3) hC0

end PlanarDrift
