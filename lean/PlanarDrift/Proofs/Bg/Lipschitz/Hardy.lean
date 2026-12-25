module

public import PlanarDrift.Statements.Bg.Lipschitz
public import PlanarDrift.Proofs.Bg.Lipschitz.Charts
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! A weighted inequality of Hardy's type in the boundary layer, for the targets `Bg.LipLayer` and
`Bg.LipLayerStrong`: the bound of `Bg.LipH10Layer` summed over the layers of widths `2⁻ᵏ t`, with
the ratio `2^{s-2}`. Also the inequality of Cauchy and Schwarz for integrals of inner products. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace PlanarDrift.Lip

theorem abs_integral_inner_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫ ∂μ| ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have e : ∫ x, ⟪f x, g x⟫ ∂μ = ⟪hf.toLp f, hg.toLp g⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [e, ← Spaces.norm_toLp_sq hf, ← Spaces.norm_toLp_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem tendsto_integral_norm_sq_zero {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr fun n => ?_
  rw [← Spaces.norm_toLp_sq (hf n), Lp.norm_toLp]
  rfl

/-- One term of the sum over the layers. -/
private theorem term_le {s t Q : ℝ} (ht : 0 < t) (k : ℕ) :
    (t / 2 ^ (k + 1)) ^ (-s) * ((2 * (t / 2 ^ k)) ^ 2 * Q) =
      (4 * 2 ^ s) * t ^ (2 - s) * Q * ((2 : ℝ) ^ (s - 2)) ^ k := by
  have h1 : (t / 2 ^ (k + 1)) ^ (-s) = t ^ (-s) * (2 ^ s * ((2 : ℝ) ^ s) ^ k) := by
    rw [Real.div_rpow ht.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 ^ (k+1)),
      div_inv_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((k+1 : ℕ):ℝ) s,
      Real.rpow_mul (by norm_num), Real.rpow_natCast, pow_succ']
  have h3 : t ^ (2 - s) = t ^ (-s) * t ^ 2 := by
    rw [show 2 - s = -s + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast ht.ne']
  have h4 : ((2 : ℝ) ^ (s - 2)) ^ k = ((2 : ℝ) ^ s) ^ k / (2 ^ k) ^ 2 := by
    rw [Real.rpow_sub (by norm_num), div_pow, Real.rpow_ofNat, ← pow_mul, ← pow_mul, mul_comm 2 k]
  rw [h1, h3, h4]; field_simp; ring

/-- The weighted bound in the layer, for exponents `0 ≤ s < 2`. -/
theorem exists_hardy (hL : Bg.LipH10Layer.Stmt) {U : Set Plane} (hU : IsLipschitzDomain U)
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → ℝ) (p : Plane → Plane),
    IsH10 U v p → ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) (layer U t) ∧
      ∫ x in layer U t, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤
        C * t ^ (2 - s) * ∫ x in U, ‖p x‖ ^ 2 := by
  obtain ⟨K, hK⟩ := hL U hU
  have hr1 : (2 : ℝ) ^ (s - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (s - 2) := by positivity
  have hr2 : 0 ≤ (1 - (2 : ℝ) ^ (s - 2))⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨4 * 2 ^ s * (1 - 2 ^ (s - 2))⁻¹ * max K 0, by positivity, fun v p h t ht => ?_⟩
  set Q := ∫ x in U, ‖p x‖ ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hKQ : 0 ≤ max K 0 * Q := by positivity
  have hm := fun τ => (isOpen_layer hU.isOpen τ).measurableSet
  have hd : ∀ x, 0 ≤ infDist x Uᶜ ^ (-s) := fun x => Real.rpow_nonneg infDist_nonneg _
  have hw0 : ∀ x, 0 ≤ infDist x Uᶜ ^ (-s) * v x ^ 2 := fun x => mul_nonneg (hd x) (sq_nonneg _)
  have hv2 : IntegrableOn (fun x => v x ^ 2) U := h.memLp.integrable_sq
  have hvm : AEStronglyMeasurable (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2)
      (volume.restrict U) :=
    ((measurable_infDist.pow_const (-s)).aestronglyMeasurable).mul hv2.aestronglyMeasurable
  have hvm' : AEMeasurable (fun x => ENNReal.ofReal (v x ^ 2)) (volume.restrict U) :=
    hv2.aemeasurable.ennreal_ofReal
  have hbd : ∀ k : ℕ, ∫⁻ x in U, (layer U (2 * (t / 2 ^ k))).indicator
      (fun x => ENNReal.ofReal ((t / 2 ^ (k + 1)) ^ (-s)) * ENNReal.ofReal (v x ^ 2)) x ≤
      ENNReal.ofReal (4 * 2 ^ s * t ^ (2 - s) * (max K 0 * Q) * ((2 : ℝ) ^ (s - 2)) ^ k) :=
      fun k => by
    rw [lintegral_indicator (hm _), Measure.restrict_restrict (hm _),
      inter_eq_left.2 (sep_subset _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hv2.mono_set (sep_subset _ _))
        (ae_of_all _ fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (term_le ht k).le)
    refine mul_le_mul_of_nonneg_left ((hK v p h _ (by positivity)).trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_right (le_max_left K 0)
      (mul_nonneg (sq_nonneg (2 * (t / 2 ^ k))) hQ)
    linarith
  have hpt : ∀ x ∈ layer U t, ENNReal.ofReal (infDist x Uᶜ ^ (-s) * v x ^ 2) ≤
      ∑' k : ℕ, (layer U (2 * (t / 2 ^ k))).indicator
        (fun x => ENNReal.ofReal ((t / 2 ^ (k + 1)) ^ (-s)) * ENNReal.ofReal (v x ^ 2)) x := by
    intro x hx
    have hx0 : 0 < infDist x Uᶜ :=
      (hU.isOpen.isClosed_compl.notMem_iff_infDist_pos (compl_nonempty hU.isBounded)).1
        (fun hc => hc hx.1)
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near ((one_le_div hx0).2 hx.2.le) one_lt_two
    rw [le_div_iff₀ hx0] at h1
    rw [div_lt_iff₀ hx0] at h2
    have h3 : t / 2 ^ (k + 1) ≤ infDist x Uᶜ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : infDist x Uᶜ < 2 * (t / 2 ^ k) := by
      have : infDist x Uᶜ ≤ t / 2 ^ k := by rw [le_div_iff₀ (by positivity)]; linarith
      have h5 : 0 < t / 2 ^ k := by positivity
      linarith
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [indicator_of_mem (show x ∈ layer U (2 * (t / 2 ^ k)) from ⟨hx.1, h4⟩),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
  have hsum : HasSum
      (fun k : ℕ => 4 * 2 ^ s * t ^ (2 - s) * (max K 0 * Q) * ((2 : ℝ) ^ (s - 2)) ^ k)
      (4 * 2 ^ s * (1 - 2 ^ (s - 2))⁻¹ * max K 0 * t ^ (2 - s) * Q) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (4 * 2 ^ s * t ^ (2 - s) * (max K 0 * Q))
    convert this using 1; ring
  have hlin : ∫⁻ x in layer U t, ENNReal.ofReal (infDist x Uᶜ ^ (-s) * v x ^ 2) ≤
      ENNReal.ofReal (4 * 2 ^ s * (1 - 2 ^ (s - 2))⁻¹ * max K 0 * t ^ (2 - s) * Q) := by
    calc _ ≤ ∫⁻ x in layer U t, ∑' k : ℕ, (layer U (2 * (t / 2 ^ k))).indicator
          (fun x => ENNReal.ofReal ((t / 2 ^ (k + 1)) ^ (-s)) * ENNReal.ofReal (v x ^ 2)) x :=
          setLIntegral_mono' (hm t) hpt
      _ ≤ ∫⁻ x in U, ∑' k : ℕ, (layer U (2 * (t / 2 ^ k))).indicator
          (fun x => ENNReal.ofReal ((t / 2 ^ (k + 1)) ^ (-s)) * ENNReal.ofReal (v x ^ 2)) x :=
          lintegral_mono_set (sep_subset _ _)
      _ = ∑' k : ℕ, ∫⁻ x in U, (layer U (2 * (t / 2 ^ k))).indicator
          (fun x => ENNReal.ofReal ((t / 2 ^ (k + 1)) ^ (-s)) * ENNReal.ofReal (v x ^ 2)) x :=
          lintegral_tsum fun k => (hvm'.const_mul _).indicator (hm _)
      _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (4 * 2 ^ s * t ^ (2 - s) * (max K 0 * Q) * ((2 : ℝ) ^ (s - 2)) ^ k) :=
          ENNReal.tsum_le_tsum hbd
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable,
            hsum.tsum_eq]
  have hmt := hvm.mono_measure
    (Measure.restrict_mono_set volume (sep_subset U fun x => infDist x Uᶜ < t))
  refine ⟨⟨hmt, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hw0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw0) hmt]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end PlanarDrift.Lip
