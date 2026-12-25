module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Flow.Variance.SquareMeanField
public import PlanarDrift.Proofs.Flow.CouplingA.Env
public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.Series.SeriesMean
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.SquareMean.Stmt`, Step 1 of Proposition 7.14, §7.10: the expectation of the modified field
is at most `Λε`. It is `∑_y 𝖱̄(y) (T x₁ + f)`, where `f` is the sum of the expectations of all
chains with the first point `0` (`SquareMeanField.lean`). The source `T x₁ + f` is odd, so
`Flow.MeanSum.Stmt` gives `Λ` times its norm. A chain with one correction has the expectation zero;
two and three corrections give `Λε²` and `Λε³` (`Flow.ClusterSum.Stmt`), and more give
`(ΛεK)⁴ ≤ Λε` (`Flow.ClusterAll.Stmt`). -/

public section

open MeasureTheory Set

namespace PlanarDrift.SquareMean

open FlowCoup FlowSeries FlowUnfold
open FlowDiff (Cor Refl refl)

/-! ### The size of the source -/

/-- One and two bonds, without isolated points: the sum over the positions has no factor `K`. -/
theorem exists_short : ∃ c : ℕ, ∀ (K : ℝ) (ℓ : ℕ), 1 ≤ K → 1 ≤ ℓ → ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
    AbsLe ({p : Fin m → Pt | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)}.indicator fun p =>
      bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Pt))
      (c * (ℓ : ℝ) ^ c) := by
  obtain ⟨c₁, h1⟩ := Flow.ClusterSum.proof (1 / 10) 1 0 (by norm_num)
  obtain ⟨c₂, h2⟩ := Flow.ClusterSum.proof (1 / 10) 2 0 (by norm_num)
  refine ⟨c₁ + c₂, fun K ℓ hK hℓ m hm hm' => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hw := FlowCoup.weight_nonneg 1 (1 / 10) (K + ℓ)
  have le {c : ℕ} (hc : c ≤ c₁ + c₂) :
      (c : ℝ) * (ℓ : ℝ) ^ c * K ^ 0 ≤ ((c₁ + c₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ (c₁ + c₂) := by
    rw [pow_zero, mul_one]
    gcongr
  have key {m c : ℕ} (hc : c ≤ c₁ + c₂) (h : (∑' p : Fin m → Fin 2 → ℤ,
      {p | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)}.indicator
        (fun p : Fin m → Fin 2 → ℤ => ENNReal.ofReal
          ((1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
            bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))) p) ≤
      ENNReal.ofReal (c * (ℓ : ℝ) ^ c * K ^ 0)) :
      AbsLe ({p : Fin m → Pt | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)}.indicator fun p =>
        bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Pt))
        (((c₁ + c₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ (c₁ + c₂)) := by
    refine (AbsLe.of_ennreal (B := c * (ℓ : ℝ) ^ c * K ^ 0) (by positivity)
      (le_trans ?_ h)).mono (le hc)
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ {p : Fin m → Pt | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)}
    · have h5 := bondProd_nonneg hw (Fin.cons 0 p : Fin (m + 1) → Pt)
      rw [indicator_of_mem hp, indicator_of_mem hp, abs_of_nonneg h5]
      exact ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left h5 (le_add_of_nonneg_right (norm_nonneg _)))
    · simp [indicator_of_notMem hp]
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact key (by omega) (h1 K ℓ hK hℓ).2
  · exact key (by omega) (h2 K ℓ hK hℓ).2

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {γ B A M C₀ q s : ℝ} {R : Bond ℓ}
  {D : Drift → Op ℓ}

/-- The sum of the expectations of the chains with at least two corrections. -/
theorem sum_meanChain_le (h : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b)) (hc : Cor μ ℓ A D)
    (hS : SumBound ℓ (Bg.weight 1 (1 / 10) M) q) (hq : 0 ≤ q) (hs : 2 * A * B * q ≤ 1 / 2)
    (h2 : ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
      AbsLe ({p : Fin m → Pt | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)}.indicator fun p =>
        bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 p : Fin (m + 1) → Pt)) s) (s0 : 0 ≤ s)
    (x : LocalSpace ℓ) :
    Summable (meanChain μ D R γ x) ∧ ‖∑' a, meanChain μ D R γ x a‖ ≤
      2 * ((2 * ((2 * A) ^ 2 * B * s) + 4 * ((2 * A) ^ 3 * B ^ 2 * s) +
        8 * (2 * A * q * (2 * A * B * q) ^ 3)) * x.osc) := by
  have hB := (h 0).B_nonneg
  have hA := (h 0).A_nonneg
  have hx := FlowCoup.osc_nonneg x
  set a := 2 * A with ha
  set r := a * B * q with hr
  have r0 : 0 ≤ r := by positivity
  have hw := FlowCoup.weight_nonneg 1 (1 / 10) M
  set β := (2 * (a ^ 2 * B * s) + 4 * (a ^ 3 * B ^ 2 * s) + 8 * (a * q * r ^ 3)) * x.osc with hβ
  have t1 : 0 ≤ a ^ 2 * B * s * x.osc := by positivity
  have t2 : 0 ≤ a ^ 3 * B ^ 2 * s * x.osc := by positivity
  have t3 : 0 ≤ a * q * r ^ 3 * x.osc := by positivity
  have β0 : 0 ≤ β := by positivity
  have hzero (m : ℕ) (p : Fin m → Pt) (hp : ¬NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)) :
      meanChain μ D R γ x ⟨m, p⟩ = 0 := by
    rw [meanChain, hc.isolated m _ _ hp]
    simp
  have hm (m : ℕ) : AbsLe (fun p : Fin m → Pt => ‖meanChain μ D R γ x ⟨m, p⟩‖)
      (β * (1 / 2) ^ m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · intro t
      refine (Finset.sum_nonpos fun p _ => ?_).trans (by positivity)
      have h1 : meanChain μ D R γ x ⟨0, p⟩ = 0 := hzero 0 p fun hn => ?_
      · simp [h1]
      · obtain ⟨j, hj, -⟩ := hn 0
        exact hj (Fin.ext (by omega))
    have hk : 0 ≤ a ^ (m + 1) * B ^ m * x.osc := by positivity
    rcases le_or_gt m 2 with hm2 | hm2
    · intro t
      calc ∑ p ∈ t, |‖meanChain μ D R γ x ⟨m, p⟩‖| ≤ ∑ p ∈ t, a ^ (m + 1) * B ^ m * x.osc *
            |{p : Fin m → Pt | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)}.indicator (fun p =>
              bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 p : Fin (m + 1) → Pt)) p| := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_norm]
            by_cases hp : NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Pt)
            · rw [indicator_of_mem (by exact hp), abs_of_nonneg (bondProd_nonneg hw _)]
              exact (norm_meanChain_le h hc x ⟨m, p⟩).trans_eq (by ring)
            · rw [hzero m p hp, norm_zero]
              positivity
        _ ≤ a ^ (m + 1) * B ^ m * x.osc * s := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (h2 m hm0 hm2 t) hk
        _ ≤ _ := by
            obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
            · rw [hβ]; linarith only [t2, t3]
            · rw [hβ]; linarith only [t1, t3]
    · intro t
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
      calc ∑ p ∈ t, |‖meanChain μ D R γ x ⟨n + 3, p⟩‖| ≤
            ∑ p ∈ t, a ^ (n + 3 + 1) * B ^ (n + 3) * x.osc *
              |bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 p : Fin (n + 3 + 1) → Pt)| := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_norm, abs_of_nonneg (bondProd_nonneg hw _)]
            exact (norm_meanChain_le h hc x ⟨n + 3, p⟩).trans_eq (by ring)
        _ ≤ a ^ (n + 3 + 1) * B ^ (n + 3) * x.osc * q ^ (n + 3 + 1) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hS.one (n + 3) t) hk
        _ = a * q * r ^ 3 * x.osc * r ^ n := by rw [hr]; ring
        _ ≤ a * q * r ^ 3 * x.osc * (1 / 2) ^ n := by gcongr
        _ = 8 * (a * q * r ^ 3 * x.osc) * (1 / 2) ^ (n + 3) := by ring
        _ ≤ _ := by
            gcongr
            rw [hβ]; linarith only [t1, t2]
  have hgeo : HasSum (fun m : ℕ => β * (1 / 2 : ℝ) ^ m) (β * 2) := hasSum_geometric_two.mul_left β
  have hsn : Summable fun a => ‖meanChain μ D R γ x a‖ := summable_sigma_of_absLe hm hgeo.summable
  refine ⟨hsn.of_norm, (norm_tsum_le_tsum_norm hsn).trans ?_⟩
  rw [hsn.tsum_sigma, mul_comm 2]
  refine hasSum_le (fun m => ?_) hsn.sigma.hasSum hgeo
  simpa only [abs_norm] using (hm m).tsum_abs_le

/-! ### The numbers -/

/-- `(εK)⁴ ≤ 81 ε`, since `4 · 47/300 > 49/100`. -/
theorem eK_pow_le {g K : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) (hK : K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ))) :
    (g ^ (49 / 100 : ℝ) * K) ^ 4 ≤ 81 * g ^ (49 / 100 : ℝ) := by
  have h0 : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg.1.le _
  have hK0 : 0 ≤ K := by linarith [hK.1]
  calc (g ^ (49 / 100 : ℝ) * K) ^ 4 ≤ (g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ))) ^ 4 := by
        gcongr
        exact hK.2
    _ = 81 * (g ^ (47 / 300 : ℝ)) ^ 4 := by
        rw [show (47 / 300 : ℝ) = 49 / 100 + -(1 / 3) by norm_num, Real.rpow_add hg.1]
        ring
    _ = 81 * g ^ (47 / 75 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg.1.le]
        norm_num
    _ ≤ _ := by
        gcongr 81 * ?_
        exact Real.rpow_le_rpow_of_exponent_ge hg.1 hg.2.le (by norm_num)

/-- The final bound: `l`, `n`, `n'` are of the class `Λ`, and so are the powers of the side. -/
theorem numbers {l n n' e K A o t s p : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hK : 0 ≤ K) (heK : (e * K) ^ 4 ≤ 81 * e) (hA : 0 ≤ A)
    (hAl : A ≤ l * e) (ho : 0 ≤ o) (hoo : o ≤ n') (ht : t ≤ A * (2 * l)) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    t + 2 * ((2 * ((2 * A) ^ 2 * n * s) + 4 * ((2 * A) ^ 3 * n ^ 2 * s) +
        8 * (2 * A * (p * K) * (2 * A * n * (p * K)) ^ 3)) * o) ≤
      (2 * l ^ 2 + 2 * ((8 * (l ^ 2 * n * s) + 32 * (l ^ 3 * n ^ 2 * s) +
        8 * (16 * 81 * (l ^ 4 * n ^ 3 * p ^ 4))) * n')) * e := by
  have e2 : e ^ 2 ≤ e := pow_le_of_le_one he he1 (by norm_num)
  have e3 : e ^ 3 ≤ e := pow_le_of_le_one he he1 (by norm_num)
  have a1 : (2 * A) ^ 2 * n * s ≤ 4 * (l ^ 2 * n * s) * e := by
    calc _ ≤ (2 * (l * e)) ^ 2 * n * s := by gcongr
      _ = 4 * (l ^ 2 * n * s) * e ^ 2 := by ring
      _ ≤ _ := by gcongr
  have a2 : (2 * A) ^ 3 * n ^ 2 * s ≤ 8 * (l ^ 3 * n ^ 2 * s) * e := by
    calc _ ≤ (2 * (l * e)) ^ 3 * n ^ 2 * s := by gcongr
      _ = 8 * (l ^ 3 * n ^ 2 * s) * e ^ 3 := by ring
      _ ≤ _ := by gcongr
  have a3 : 2 * A * (p * K) * (2 * A * n * (p * K)) ^ 3 ≤
      16 * 81 * (l ^ 4 * n ^ 3 * p ^ 4) * e := by
    calc _ ≤ 2 * (l * e) * (p * K) * (2 * (l * e) * n * (p * K)) ^ 3 := by gcongr
      _ = 16 * (l ^ 4 * n ^ 3 * p ^ 4) * (e * K) ^ 4 := by ring
      _ ≤ 16 * (l ^ 4 * n ^ 3 * p ^ 4) * (81 * e) := by gcongr
      _ = _ := by ring
  have a4 : t ≤ 2 * l ^ 2 * e := by
    calc t ≤ A * (2 * l) := ht
      _ ≤ l * e * (2 * l) := by gcongr
      _ = _ := by ring
  have a5 : (2 * ((2 * A) ^ 2 * n * s) + 4 * ((2 * A) ^ 3 * n ^ 2 * s) +
        8 * (2 * A * (p * K) * (2 * A * n * (p * K)) ^ 3)) * o ≤
      (8 * (l ^ 2 * n * s) + 32 * (l ^ 3 * n ^ 2 * s) +
        8 * (16 * 81 * (l ^ 4 * n ^ 3 * p ^ 4))) * e * n' := by
    refine mul_le_mul ?_ hoo ho (by positivity)
    linarith only [a1, a2, a3]
  linarith only [a4, a5]

/-- The coefficient of `numbers` increases with `s` and `p`. -/
private lemma numbers_mono {l n n' e s s' p p' : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (he : 0 ≤ e) (hs : s ≤ s') (hp0 : 0 ≤ p) (hp : p ≤ p') :
    (2 * l ^ 2 + 2 * ((8 * (l ^ 2 * n * s) + 32 * (l ^ 3 * n ^ 2 * s) +
        8 * (16 * 81 * (l ^ 4 * n ^ 3 * p ^ 4))) * n')) * e ≤
      (2 * l ^ 2 + 2 * ((8 * (l ^ 2 * n * s') + 32 * (l ^ 3 * n ^ 2 * s') +
        8 * (16 * 81 * (l ^ 4 * n ^ 3 * p' ^ 4))) * n')) * e := by
  gcongr

end PlanarDrift.SquareMean

namespace PlanarDrift

open FlowCoup FlowSeries FlowUnfold SquareMean in
/-- §7.10, from `Flow.MeanSum.Stmt`. -/
theorem Flow.SquareMean.proof_of (HS : Flow.MeanSum.Stmt) : Flow.SquareMean.Stmt := by
  intro L
  have HI : Flow.Isolated.Stmt := Flow.Isolated.proof_of Flow.MeanCorrection.proof
  have HF : Flow.FreeBond.Stmt := Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
  obtain ⟨C₀, hC₀⟩ := FlowSeries.exists_convConst
  obtain ⟨g₁, hg₁, H1⟩ := Flow.SeriesMean.proof_of HF Flow.MeanBond.proof L
  obtain ⟨N, g₂, hg₂, H2⟩ := Flow.MeanBond.proof L
  obtain ⟨g₃, hg₃, h3⟩ := FlowSeries.exists_small (L + L) N hC₀
  obtain ⟨C, hC⟩ := exists_sumBound Flow.ClusterAll.proof
  obtain ⟨g₄, hg₄, h4⟩ := exists_small_chain L N C
  obtain ⟨N', g₅, hg₅, H5⟩ := HS L
  obtain ⟨c, hc'⟩ := exists_short
  obtain ⟨Z, hZ⟩ : LogBd fun g => logs N' g * (2 * logs L g ^ 2 + 2 * ((8 * (logs L g ^ 2 *
      logs N g * (c * logs L g ^ c)) + 32 * (logs L g ^ 3 * logs N g ^ 2 * (c * logs L g ^ c)) +
        8 * (16 * 81 * (logs L g ^ 4 * logs N g ^ 3 * (C * logs L g ^ C) ^ 4))) *
          (logs N' g + 2 * logs L g))) := by
    have k {a : ℝ} (ha : 0 ≤ a) := LogBd.const ha
    have hs : LogBd fun g => c * logs L g ^ c := (k (Nat.cast_nonneg c)).mul ((LogBd.logs L).pow c)
    have hp : LogBd fun g => C * logs L g ^ C := (k (Nat.cast_nonneg C)).mul ((LogBd.logs L).pow C)
    exact (LogBd.logs N').mul (((k zero_le_two).mul ((LogBd.logs L).pow 2)).add
      ((k zero_le_two).mul ((((k (by norm_num)).mul ((((LogBd.logs L).pow 2).mul
        (.logs N)).mul hs)).add ((k (by norm_num)).mul ((((LogBd.logs L).pow 3).mul
          ((LogBd.logs N).pow 2)).mul hs))).add ((k (by norm_num)).mul ((k (by norm_num)).mul
            ((((LogBd.logs L).pow 4).mul ((LogBd.logs N).pow 3)).mul (hp.pow 4))))
              |>.mul ((LogBd.logs N').add ((k zero_le_two).mul (.logs L))))))
  refine ⟨Z, min (min (min g₁ g₂) (min g₃ g₄)) g₅, by positivity,
    fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  have hg0 := hr.g_mem
  have hK := hr.length_mem.1
  have hK0 : 0 ≤ K := by linarith
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hM := FlowSeries.one_le_length hr
  have hA := hr.size_nonneg
  have hT := (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hc := FlowDiff.Cor.of Flow.MeanCorrection.proof HI hμ hℓ hD
  have hc1 := isCor_of Flow.MeanCorrection.proof hμ hℓ hD
  obtain ⟨b1, b2, -, -, hb, -⟩ := H2 g σ K A ℓ R _ hg.1.1.2 hr hR hT
  have hS (b) := (h3 g σ K (2 * A) ℓ _ _ hg.1.2.1 (FlowSeries.range_double hr) hb (hc1.bound b)).1
  have hs := h4 g σ K A ℓ hg.1.2.2 hr
  obtain ⟨S1, S2, -, S4⟩ := H5 g σ K K A ℓ R R _ _ _ hg.2
    ⟨hr, hr, le_rfl, by linarith, hR, hR⟩ hT rfl rfl
  set T := ∫ b, D b ∂μ with hTdef
  set Rm := meanBond (1 - (K ^ 2)⁻¹) R T with hRm
  set x := linearHat K Rm T 0 with hx
  set x₁ := LocalSpace.coord ℓ 0 with hx₁
  set f := ∑' a, meanChain μ D Rm (1 - (K ^ 2)⁻¹) x a with hf
  obtain ⟨sf, nf⟩ := sum_meanChain_le hS hc (hC ℓ K hK hℓ) (by positivity) hs
    (hc' K ℓ hK hℓ) (by positivity) x
  obtain ⟨iS, eS⟩ := integral_series hS hc (hC ℓ K hK hℓ) (by positivity) hs x sf
  -- the field as a constant and a series with the centred corrections
  have e1 : x = x₁ + (1 - (K ^ 2)⁻¹) • ∑' y, Rm y (T x₁) := by
    rw [hx, linearHat, ← (Equiv.neg Pt).tsum_eq fun y => Rm y (T x₁)]
    rfl
  have e2 (b : Drift) : linearField K R D 0 b 0 = ∑' y, Rm y (T x₁) +
      seriesSum (1 - (K ^ 2)⁻¹) Rm (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0 := by
    have hq : Summable fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖correctionAt D b z x₁‖ := by
      refine Summable.of_nonneg_of_le
        (fun z => mul_nonneg (FlowCoup.weight_nonneg _ _ _ _) (norm_nonneg _)) (fun z => ?_)
        ((hC₀.sum_zero _ hM).1.mul_right (A * ‖x₁‖))
      exact mul_le_mul_of_nonneg_left ((correctionAt D b z).le_of_opNorm_le (hD.norm_le _) _)
        (FlowCoup.weight_nonneg _ _ _ _)
    rw [linearField, H1 g σ K A ℓ R T (correctionAt D b) _ hg.1.1.1 hr hR hT
      (fun z => ⟨hD.norm_le _, hD.one _⟩) hq 0, e1, ← seriesSum_add_const (hS b) x₁ (T x₁) 0]
    refine congrArg (fun q => seriesSum _ _ _ q 0) (funext fun z' => ?_)
    simp [centredAt, hTdef]
  have e3 : ∫ b, linearField K R D 0 b 0 ∂μ = ∑' y, Rm y (T x₁ + f) := by
    simp only [e2, map_add]
    rw [integral_add (integrable_const _) iS, eS, (S1 (T x₁)).1.tsum_add (S1 f).1]
    simp [hf]
  -- the source is odd
  obtain ⟨Sd, Ss, hrefl⟩ := FlowDiff.exists_refl Flow.SpaceMaps.proof hr.three_le
  have r1 : T.comp Sd = Ss.comp T := FlowDiff.comp_refl Flow.SpaceBasic.proof hrefl
    (hT.symm _ FlowDiff.isSquareSymm_refl)
  have r2 := FlowDiff.meanBond_refl
    (FlowDiff.freeBond_refl Flow.SpaceBasic.proof hrefl hr.three_le hR) r1 b1 b2
  have r3 : Sd x₁ = -x₁ := FlowDiff.refl_coord Flow.SpaceBasic.proof hr.three_le hrefl 0
  have r4 : Sd x = -x := FlowDiff.linearHat_refl r2 r1 r3 fun u => (S1 u).1
  have r5 := sum_refl hμ hc (FlowDiff.centred_refl Flow.SpaceBasic.proof hrefl hD r1) r2 r4 sf
  have r6 : Ss (T x₁) = -T x₁ := by
    have := congrArg (fun S : Op ℓ => S x₁) r1
    simp only [ContinuousLinearMap.comp_apply, r3, map_neg] at this
    exact this.symm
  have hodd : (T x₁ + f).IsOdd := FlowDiff.isOdd_of_neg hrefl (by
    rw [map_add, r6, hf, r5, neg_add])
  have h6 := (S1 (T x₁ + f)).2.1
  rw [(S2 _).1 hodd, mul_zero, zero_smul, sub_zero] at h6
  -- the sizes
  have l0 := FlowSeries.logs_nn hg0 L
  have n0 := FlowSeries.logs_nn hg0 N
  have n0' := FlowSeries.logs_nn hg0 N'
  have he0 : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg0.1.le _
  have he1 : g ^ (49 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hg0.1.le hg0.2.le (by norm_num)
  have nx : ‖x₁‖ ≤ 2 * logs L g := (norm_coord_le hℓ0 0).trans (by linarith only [hr.side_le])
  have ox : x.osc ≤ logs N' g + 2 * logs L g := by
    calc x.osc ≤ ‖x‖ := FlowBonds.osc_le_norm x
      _ = ‖(x - x₁) + x₁‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((S4 0).1.trans (mul_le_of_le_one_right n0' he1)) nx)
  have nT : ‖T x₁‖ ≤ A * (2 * logs L g) :=
    (T.le_of_opNorm_le hT.norm_le x₁).trans (by gcongr)
  have key := numbers l0 n0 he0 he1 hK0 (eK_pow_le hg0 hr.length_mem) hA hr.size_le
    (FlowCoup.osc_nonneg x) ox nT (s := c * (ℓ : ℝ) ^ c) (p := C * (ℓ : ℝ) ^ C) (by positivity)
    (by positivity)
  rw [e3]
  have o0 : 0 ≤ logs N' g + 2 * logs L g := by positivity
  have hpow (k : ℕ) : k * (ℓ : ℝ) ^ k ≤ k * logs L g ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0.le hr.side_le k) k.cast_nonneg
  calc ‖∑' y, Rm y (T x₁ + f)‖ ≤ logs N' g * ‖T x₁ + f‖ := h6
    _ ≤ logs N' g * ((2 * logs L g ^ 2 + 2 * ((8 * (logs L g ^ 2 *
      logs N g * (c * logs L g ^ c)) + 32 * (logs L g ^ 3 * logs N g ^ 2 * (c * logs L g ^ c)) +
        8 * (16 * 81 * (logs L g ^ 4 * logs N g ^ 3 * (C * logs L g ^ C) ^ 4))) *
          (logs N' g + 2 * logs L g))) * g ^ (49 / 100 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ((((norm_add_le _ _).trans
          (add_le_add le_rfl nf)).trans key).trans ?_) n0'
        exact numbers_mono l0 n0 o0 he0 (hpow c) (by positivity) (hpow C)
    _ ≤ logs Z g * g ^ (49 / 100 : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hZ g hg0).2 he0

/-- §7.10. -/
theorem Flow.SquareMean.proof : Flow.SquareMean.Stmt :=
  Flow.SquareMean.proof_of (Flow.MeanSum.proof_of Flow.FreeSum.proof)

end PlanarDrift
