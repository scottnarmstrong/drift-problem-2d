module

public import PlanarDrift.Proofs.Residual.Comparison.Matched
public import Mathlib.Analysis.Complex.ExponentialBounds
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The iteration over concentric squares, §11.3 and §11.4: the abstract iteration, the
crude bound for `χ - 1` in the halo from the norms in `L⁴`, and the numbers. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Comparison

variable {μ : Measure Drift} {Q η P δ s r : ℝ} {N : ℕ} {X : Plane} {b d : Drift}

/-- The iteration: `α_j ≤ κ α_{j+2} + c` and a crude bound `a₀` in a large square. -/
lemma iterate_squares {f : Plane → ℝ} {κ c c' a₀ T : ℝ} (hκ : 0 ≤ κ) (hc : κ * c' + c ≤ c')
    (hc' : 0 ≤ c') (ha₀ : 0 ≤ a₀)
    (step : ∀ L : ℝ, 8 ≤ L → L ≤ T → ∀ a : ℝ, 0 ≤ a → (∀ u ∈ openSquare 0 (L + 4), |f u| ≤ a) →
      ∀ u ∈ openSquare 0 L, |f u| ≤ κ * a + c)
    (crude : ∀ u ∈ openSquare 0 T, |f u| ≤ a₀) (n : ℕ) :
    ∀ L : ℝ, 8 ≤ L → L + 4 * n ≤ T → ∀ u ∈ openSquare 0 L, |f u| ≤ κ ^ n * a₀ + c' := by
  induction n with
  | zero =>
    intro L _ h2 u hu
    have := crude u (Hoelder.openSquare_mono 0 (by simpa using h2) hu)
    simpa using this.trans (le_add_of_nonneg_right hc')
  | succ n ih =>
    intro L h1 h2 u hu
    push_cast at h2
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    refine (step L h1 (by linarith) (κ ^ n * a₀ + c') (by positivity)
      (ih (L + 4) (by linarith) (by linarith)) u hu).trans ?_
    rw [pow_succ]
    linarith [mul_comm (κ ^ n) κ, mul_assoc κ (κ ^ n) a₀]

lemma nat_div_bounds (N : ℕ) : (N : ℝ) / 8 - 1 ≤ ((N / 8 : ℕ) : ℝ) ∧
    ((N / 8 : ℕ) : ℝ) ≤ (N : ℝ) / 8 := by
  have h : N < 8 * (N / 8) + 8 := by omega
  have h1 : (N : ℝ) < 8 * ((N / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast h
  have h' : 8 * (N / 8) ≤ N := by omega
  have h2 : 8 * ((N / 8 : ℕ) : ℝ) ≤ N := by exact_mod_cast h'
  constructor <;> linarith

/-- The factor of the crude bound, §11.3: `(log 2)/8 - 1/16 > 1/100`. -/
lemma crude_factor (N : ℕ) :
    (1 / 2 : ℝ) ^ (N / 8) * (N * Real.exp (N / 100)) ≤ 200 * Real.exp (-(N / 16)) := by
  have hl := Real.log_two_gt_d9
  have h1 := (nat_div_bounds N).1
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have e1 : (1 / 2 : ℝ) ^ (N / 8) = Real.exp (-(((N / 8 : ℕ) : ℝ) * Real.log 2)) := by
    rw [← Real.log_pow, ← Real.log_inv, Real.exp_log (by positivity), one_div, inv_pow]
  have h2 : (1 / 2 : ℝ) ^ (N / 8) ≤ 2 * Real.exp (-(N / 8 * Real.log 2)) := by
    have : (2 : ℝ) * Real.exp (-(N / 8 * Real.log 2)) =
        Real.exp (Real.log 2 + -(N / 8 * Real.log 2)) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [e1, this]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : (N : ℝ) ≤ 100 * Real.exp (N / 100) := by
    linarith [Real.add_one_le_exp ((N : ℝ) / 100)]
  have h3' : (N : ℝ) ≤ 72 * Real.exp (0.0139 * N) := by
    linarith [Real.add_one_le_exp (0.0139 * (N : ℝ))]
  calc _ ≤ 2 * Real.exp (-(N / 8 * Real.log 2)) *
        (72 * Real.exp (0.0139 * N) * Real.exp (N / 100)) := by gcongr
    _ = 144 * Real.exp (-(N / 8 * Real.log 2) + (0.0139 * N + N / 100)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 144 * Real.exp (-(N / 16)) := by
        gcongr
        nlinarith
    _ ≤ _ := by linarith [Real.exp_pos (-((N : ℝ) / 16))]

/-! ### Norms of `χ - 1` -/

lemma avgNorm_le_of_sup {y : Plane} {l a : ℝ} (hl : 0 < l) {f : Plane → ℝ}
    (hf : Continuous f) (h : ∀ u ∈ openSquare y l, |f u| ≤ a) :
    avgNorm 2 y l f ≤ ENNReal.ofReal a := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := y) hl
  have h1 : ∀ᵐ u ∂squareMeasure y l, ‖f u‖ ≤ a := Norms.ae_squareMeasure
    (ae_restrict_of_forall_mem (Spaces.isOpen_openSquare y l).measurableSet h)
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable h1).trans ?_
  simp

lemma avgNorm_rescale {p : ℝ≥0∞} (hs : 0 < s) (hN : (0 : ℝ) < N) (f : Plane → ℝ) :
    avgNorm p X (N * s) f = avgNorm p 0 N (rescale X s f) := by
  rw [Norms.avgNorm_eq (by positivity), Norms.avgNorm_eq hN]
  congr 1
  funext x
  rw [rescale, zero_add, smul_smul, mul_comm s]

/-- The crude bound for `χ - 1` in a square `3V` in the halo, by the Cauchy–Schwarz inequality. -/
theorem crude_average (H : Gauges) (h : QuotientSetting μ Q η P N δ s r X b d) {R G : ℝ}
    (hR0 : 0 ≤ R) (hG0 : 0 ≤ G)
    (hR : avgNorm 4 X (N * s) (density η b r) ≤ ENNReal.ofReal R)
    (hG : avgNorm 4 X (N * s) (fun y => (density η d s y)⁻¹) ≤ ENNReal.ofReal G) {y : Plane}
    (hy : openSquare y 3 ⊆ openSquare 0 N) :
    avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤
      ENNReal.ofReal (1 + N * (R * G)) := by
  obtain ⟨hs, hr⟩ := setting_pos h
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le
  have hN : (0 : ℝ) < N := by linarith
  have G₁ := H.unit h.eta_pos hr hs b X
  have G₂ := H.unit_self h.eta_pos hs d X
  have cχ := continuous_quotient H h
  rw [avgNorm_rescale hs hN] at hR hG
  have hpr := Norms.isProbabilityMeasure_squareMeasure (z := y) (l := 3) (by norm_num)
  have c2 : Continuous (rescale X s fun y => (density η d s y)⁻¹) :=
    G₂.cont_rho.inv₀ fun y => (G₂.rho_pos y).ne'
  have h1 : avgNorm 2 0 N (densityQuotient η b d r s X) ≤ ENNReal.ofReal R * ENNReal.ofReal G := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (μ := squareMeasure 0 N)
      G₁.cont_rho.aestronglyMeasurable c2.aestronglyMeasurable
    refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul' hR hG))
    rfl
  have h3 := Norms.avgNorm_restrict hN (by norm_num) hy (densityQuotient η b d r s X)
  have h4 : avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤
      avgNorm 2 y 3 (densityQuotient η b d r s X) + avgNorm 2 y 3 fun _ => (1 : ℝ) :=
    eLpNorm_sub_le (by norm_num)
  have h5 : avgNorm 2 y 3 (fun _ => (1 : ℝ)) ≤ ENNReal.ofReal 1 :=
    avgNorm_le_of_sup (by norm_num) continuous_const fun u _ => by simp
  refine (h4.trans (add_le_add (h3.trans (mul_le_mul_right h1 _)) h5)).trans ?_
  rw [← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (N : ℝ) / 3 * (R * G) ≤ N * (R * G) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The crude bound at the points whose square `3V` is in the halo. -/
theorem crude_sup {C δ₁ : ℝ}
    (hM : ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
      (b d : Drift), QuotientSetting μ Q η P N δ s r X b d → δ ≤ δ₁ →
      ∀ (y : Plane) (p : Plane → Plane) (M : ℝ), openSquare y 3 ⊆ openSquare 0 N →
      IsH1 (openSquare y 3) (densityQuotient η b d r s X) p → 0 ≤ M →
      avgNorm 2 y 3 (fun u => densityQuotient η b d r s X u - 1) ≤ ENNReal.ofReal M →
      ∀ u ∈ openSquare y 2,
        |densityQuotient η b d r s X u - 1| ≤ C * (M + (1 - (s / r) ^ 2) * δ))
    (H : Gauges) (h : QuotientSetting μ Q η P N δ s r X b d) (hδ : δ ≤ δ₁) {R G : ℝ}
    (hR0 : 0 ≤ R) (hG0 : 0 ≤ G)
    (hR : avgNorm 4 X (N * s) (density η b r) ≤ ENNReal.ofReal R)
    (hG : avgNorm 4 X (N * s) (fun y => (density η d s y)⁻¹) ≤ ENNReal.ofReal G) :
    ∀ u ∈ openSquare 0 ((N : ℝ) - 4), |densityQuotient η b d r s X u - 1| ≤
      C * (1 + N * (R * G) + (1 - (s / r) ^ 2) * δ) := by
  intro u hu
  have hy : openSquare u 3 ⊆ openSquare 0 N := Norms.square_subset_of_mem hu (by linarith)
  obtain ⟨p, hp⟩ := exists_gradient H h
  exact hM μ Q η P N δ s r X b d h hδ u p _ hy (hp u 3) (by positivity)
    (crude_average H h hR0 hG0 hR hG hy) u fun i => by simp

/-- The third condition of `𝒢(□)`. -/
lemma moments_le {x : Plane} (hG : IsGoodHalo μ Q η P N δ s x d) :
    avgNorm 4 x (N * s) (density η d s) ≤ ENNReal.ofReal (coupling η Q s ^ (-P)) ∧
      avgNorm 4 x (N * s) (fun y => (density η d s y)⁻¹) ≤
        ENNReal.ofReal (coupling η Q s ^ (-P)) :=
  ⟨le_self_add.trans hG.moments, le_add_self.trans hG.moments⟩

end PlanarDrift.Comparison
