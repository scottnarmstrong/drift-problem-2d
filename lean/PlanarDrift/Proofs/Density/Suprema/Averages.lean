module

public import PlanarDrift.Defs.Density
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Good.RatiosA.Density

/-! The logarithmic averages `M_r(y; w)` and `M̄_s(y; w)` (§9.2) of positive continuous
functions: multiples, continuity for locally uniform convergence, and the parts of `x.s8.psi` for
the weight `ψ_s` which they need. For `Density.RingSup`, `Density.NeighborSup`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensitySup

open RatiosA (ringProfile_nonneg hasCompactSupport_ringProfile integral_ringProfile_pos
  ringDensity_nonneg)

theorem dist_le_of_mem_openSquare {x z : Plane} {l : ℝ} (h : z ∈ openSquare x l) :
    dist z x ≤ l := by
  have h0 := h 0
  have h1 := h 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (z 0 - x 0)]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, Real.sqrt_le_left hl]
  nlinarith [abs_nonneg (z 0 - x 0), abs_nonneg (z 1 - x 1)]

/-! ### Logarithms -/

theorem continuousOn_log {K : Set Plane} {w : Plane → ℝ} (hw : ContinuousOn w K)
    (hpos : ∀ x ∈ K, 0 < w x) : ContinuousOn (fun x => Real.log (w x)) K :=
  hw.log fun x hx => (hpos x hx).ne'

theorem abs_log_sub_log_le {a b δ : ℝ} (hb : 0 < b) (hδ : δ ≤ 1 / 2) (h : |a - b| ≤ δ * b) :
    |Real.log a - Real.log b| ≤ 2 * δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hb
  have ha : b / 2 ≤ a := by nlinarith
  have ha0 : 0 < a := by linarith
  rw [abs_le]
  constructor
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hb ha0)
    rw [Real.log_div hb.ne' ha0.ne'] at h3
    have h4 : b / a - 1 ≤ 2 * δ := by
      rw [div_sub_one ha0.ne', div_le_iff₀ ha0]
      nlinarith
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
    rw [Real.log_div ha0.ne' hb.ne'] at h3
    have h4 : a / b - 1 ≤ δ := by
      rw [div_sub_one hb.ne', div_le_iff₀ hb]
      linarith
    linarith

/-- The logarithms converge uniformly on compact sets. -/
theorem eventually_log_le {V K : Set Plane} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ} (h0 : ContinuousOn w₀ V) (hpos : ∀ x ∈ V, 0 < w₀ x)
    (h : TendstoLocallyUniformlyOn w w₀ atTop V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |Real.log (w n x) - Real.log (w₀ x)| ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (h0.mono hKV)
  have hm : 0 < w₀ x₀ := hpos _ (hKV hx₀)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 h K hKV hK
  have hδ : 0 < min (1 / 2) (ε / 2) := lt_min (by norm_num) (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ (mul_pos hδ hm)] with n hn x hx
  have h1 : w₀ x₀ ≤ w₀ x := hmin hx
  have h2 := hn x hx
  rw [dist_comm, Real.dist_eq] at h2
  refine (abs_log_sub_log_le (hpos _ (hKV hx)) (min_le_left _ _)
    (h2.le.trans (mul_le_mul_of_nonneg_left h1 hδ.le))).trans ?_
  linarith [min_le_right (1 / 2) (ε / 2)]

/-! ### Averages over squares -/

theorem integrableOn_square {K : Set Plane} (hK : IsCompact K) {g : Plane → ℝ}
    (hg : ContinuousOn g K) {y : Plane} {r : ℝ} (h : openSquare y r ⊆ K) :
    IntegrableOn g (openSquare y r) :=
  (hg.integrableOn_compact hK).mono_set h

theorem average_shift (g : Plane → ℝ) (y : Plane) (r : ℝ) :
    ⨍ x in openSquare y r, g x = ⨍ x in openSquare 0 r, g (x + y) := by
  have hp : (fun x : Plane => x + y) ⁻¹' openSquare y r = openSquare 0 r := by
    ext x
    exact forall_congr' fun i => by simp
  have hm := measurePreserving_add_right (volume : Measure Plane) y
  have he : MeasurableEmbedding fun x : Plane => x + y := measurableEmbedding_addRight y
  rw [setAverage_eq, setAverage_eq, ← hp, hm.setIntegral_preimage_emb he, measureReal_def,
    measureReal_def, hm.measure_preimage_emb he]

theorem abs_average_sub_le {f g : Plane → ℝ} {y : Plane} {r ε : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (openSquare y r)) (hg : IntegrableOn g (openSquare y r))
    (h : ∀ x ∈ openSquare y r, |f x - g x| ≤ ε) :
    |(⨍ x in openSquare y r, f x) - ⨍ x in openSquare y r, g x| ≤ ε := by
  have h0 := Spaces.volume_openSquare_ne_zero y hr
  have h1 := Spaces.volume_openSquare_ne_top y r
  have hpos : 0 < volume.real (openSquare y r) := ENNReal.toReal_pos h0 h1
  rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hf hg, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const (f := fun x => f x - g x) h1.lt_top h

theorem average_add_const {f : Plane → ℝ} {y : Plane} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (openSquare y r)) (c : ℝ) :
    ⨍ x in openSquare y r, (c + f x) = c + ⨍ x in openSquare y r, f x := by
  have h0 := Spaces.volume_openSquare_ne_zero y hr
  have h1 := Spaces.volume_openSquare_ne_top y r
  have hpos : 0 < volume.real (openSquare y r) := ENNReal.toReal_pos h0 h1
  have hc : IntegrableOn (fun _ : Plane => c) (openSquare y r) := integrableOn_const h1
  rw [setAverage_eq, setAverage_eq, integral_add hc hf, setIntegral_const,
    smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

theorem logMean_const_mul {K : Set Plane} (hK : IsCompact K) {w : Plane → ℝ}
    (hw : ContinuousOn w K) (hpos : ∀ x ∈ K, 0 < w x) {c : ℝ} (hc : 0 < c) {y : Plane} {r : ℝ}
    (hr : 0 < r) (h : openSquare y r ⊆ K) :
    logMean r y (fun x => c * w x) = Real.log c + logMean r y w := by
  rw [logMean, logMean,
    ← average_add_const hr (integrableOn_square hK (continuousOn_log hw hpos) h)]
  rw [setAverage_eq, setAverage_eq]
  congr 1
  refine setIntegral_congr_fun (Norms.isOpen_openSquare y r).measurableSet fun x hx => ?_
  exact Real.log_mul hc.ne' (hpos x (h hx)).ne'

theorem abs_average_sub_const_le {f : Plane → ℝ} {y : Plane} {r c L : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (openSquare y r)) (h : ∀ x ∈ openSquare y r, |f x - c| ≤ L) :
    |(⨍ x in openSquare y r, f x) - c| ≤ L := by
  have h0 := Spaces.volume_openSquare_ne_zero y hr
  have h1 := Spaces.volume_openSquare_ne_top y r
  have hc : IntegrableOn (fun _ : Plane => c) (openSquare y r) := integrableOn_const h1
  have h2 := abs_average_sub_le hr hf hc h
  rwa [setAverage_const h0 h1] at h2

/-- The average over a square of a function which is continuous on a compact set depends on the
centre continuously. -/
theorem eventually_average_shift {K : Set Plane} (hK : IsCompact K) {g : Plane → ℝ}
    (hg : ContinuousOn g K) {r : ℝ} (hr : 0 < r) {ι : Type*} {l : Filter ι} {ys : ι → Plane}
    {y : Plane} (hy : Tendsto ys l (𝓝 y)) (hs : ∀ᶠ n in l, openSquare (ys n) r ⊆ K)
    (hs0 : openSquare y r ⊆ K) :
    Tendsto (fun n => ⨍ x in openSquare (ys n) r, g x) l (𝓝 (⨍ x in openSquare y r, g x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) (ε / 2) (by linarith)
  have hsh : ∀ t : Plane, openSquare t r ⊆ K → (∀ x ∈ openSquare 0 r, x + t ∈ K) ∧
      IntegrableOn (fun x => g (x + t)) (openSquare 0 r) := fun t ht => by
    have hp : (fun x : Plane => x + t) ⁻¹' openSquare t r = openSquare 0 r := by
      ext x
      exact forall_congr' fun i => by simp
    have hm := measurePreserving_add_right (volume : Measure Plane) t
    refine ⟨fun x hx => ht (by rw [← hp] at hx; exact hx), ?_⟩
    rw [← hp]
    exact (hm.integrableOn_comp_preimage (measurableEmbedding_addRight t)).2
      (integrableOn_square hK hg ht)
  filter_upwards [Metric.tendsto_nhds.1 hy δ hδ, hs] with n hn hsn
  rw [Real.dist_eq, average_shift g (ys n), average_shift g y]
  refine (abs_average_sub_le (ε := ε / 2) hr (hsh _ hsn).2 (hsh _ hs0).2 fun x hx => ?_).trans_lt
    (by linarith)
  exact (hu _ ((hsh _ hsn).1 x hx) _ ((hsh _ hs0).1 x hx) (by simpa using hn)).le

/-- `M_r(yₙ; wₙ) → M_r(y; w)`. -/
theorem tendsto_logMean {V K : Set Plane} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ} (hw : ∀ n, ContinuousOn (w n) V ∧ ∀ x ∈ V, 0 < w n x)
    (h0 : ContinuousOn w₀ V) (hpos : ∀ x ∈ V, 0 < w₀ x)
    (h : TendstoLocallyUniformlyOn w w₀ atTop V) {r : ℝ} (hr : 0 < r) {ys : ℕ → Plane}
    {y : Plane} (hy : Tendsto ys atTop (𝓝 y)) (hs : ∀ n, openSquare (ys n) r ⊆ K)
    (hs0 : openSquare y r ⊆ K) :
    Tendsto (fun n => logMean r (ys n) (w n)) atTop (𝓝 (logMean r y w₀)) := by
  have hl := continuousOn_log (h0.mono hKV) fun x hx => hpos x (hKV hx)
  have h1 := eventually_average_shift hK hl hr hy (Eventually.of_forall hs) hs0
  have h2 : Tendsto (fun n => logMean r (ys n) (w n) - logMean r (ys n) w₀) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [eventually_log_le hV hK hKV h0 hpos h (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    refine (abs_average_sub_le (ε := ε / 2) hr (integrableOn_square hK (continuousOn_log
      ((hw n).1.mono hKV) fun x hx => (hw n).2 x (hKV hx)) (hs n))
      (integrableOn_square hK hl (hs n)) fun x hx => hn x (hs n hx)).trans_lt (by linarith)
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  simp [logMean]

/-! ### The weight `ψ_s` -/

theorem continuous_ringProfile : Continuous ringProfile := by
  have h : Continuous expNegInvGlue := expNegInvGlue.contDiff (n := 0) |>.continuous
  exact (h.comp (by fun_prop)).mul (h.comp (by fun_prop))

theorem ringProfile_support {y : Plane} (h : ringProfile y ≠ 0) :
    1 / 3 < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < 2 / 3 := by
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  constructor
  · by_contra hn
    exact h1 (expNegInvGlue.zero_of_nonpos (by linarith))
  · by_contra hn
    exact h2 (expNegInvGlue.zero_of_nonpos (by linarith))

theorem continuous_ringDensity (s : ℝ) : Continuous (ringDensity s) :=
  continuous_const.mul (continuous_const.mul (continuous_ringProfile.comp (by fun_prop)))

theorem ringDensity_support {s : ℝ} (hs : 0 < s) {y : Plane} (h : ringDensity s y ≠ 0) :
    s / 2 < ‖y‖ ∧ ‖y‖ < s := by
  obtain ⟨h1, h2⟩ := ringProfile_support (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs] at h1 h2
  have e : ‖y‖ = s * (s⁻¹ * ‖y‖) := by field_simp
  have h0 : 0 ≤ s⁻¹ * ‖y‖ := by positivity
  rw [e]
  constructor
  · have : 1 / 2 < s⁻¹ * ‖y‖ := by nlinarith
    nlinarith
  · have : s⁻¹ * ‖y‖ < 1 := by nlinarith
    nlinarith

theorem integral_ringDensity {s : ℝ} (hs : 0 < s) (y : Plane) :
    ∫ x, ringDensity s (x - y) = 1 := by
  rw [integral_sub_right_eq_self (ringDensity s) y]
  simp only [ringDensity]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_inv_smul,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
  have := integral_ringProfile_pos.ne'
  field_simp

/-! ### Averages over annuli -/

/-- The closed annulus which contains all squares in `M̄_s(y; w)`. -/
@[expose] def closedRing (y : Plane) (s : ℝ) : Set Plane :=
  {x | 2 / 5 * s ≤ dist x y ∧ dist x y ≤ 11 / 10 * s}

theorem isCompact_closedRing (y : Plane) (s : ℝ) : IsCompact (closedRing y s) := by
  refine (isCompact_closedBall y (11 / 10 * s)).of_isClosed_subset ?_ fun x hx => hx.2
  exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

theorem square_subset_ring {y x : Plane} {s : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ dist x y)
    (h2 : dist x y ≤ s) : openSquare x (s / 16) ⊆ closedRing y s := fun z hz => by
  have h3 := dist_le_of_mem_openSquare hz
  have h4 := dist_triangle z x y
  have h5 := dist_triangle x z y
  rw [dist_comm x z] at h5
  constructor <;> linarith

theorem ring_congr {y : Plane} {s : ℝ} (hs : 0 < s) {f g : Plane → ℝ}
    (h : ∀ x, s / 2 ≤ dist x y → dist x y ≤ s → f x = g x) (x : Plane) :
    ringDensity s (x - y) * f x = ringDensity s (x - y) * g x := by
  by_cases h0 : ringDensity s (x - y) = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := ringDensity_support hs h0
    rw [← dist_eq_norm] at h1 h2
    rw [h x h1.le h2.le]

theorem integrable_ring {y : Plane} {s : ℝ} (hs : 0 < s) {w : Plane → ℝ}
    (hw : ContinuousOn w (closedRing y s)) (hpos : ∀ x ∈ closedRing y s, 0 < w x) :
    Integrable fun x => ringDensity s (x - y) * logMean (s / 16) x w := by
  set A : Set Plane := {x | s / 2 ≤ dist x y ∧ dist x y ≤ s}
  have hA : IsCompact A := by
    refine (isCompact_closedBall y s).of_isClosed_subset ?_ fun x hx => hx.2
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have h1 : ContinuousOn (fun x => logMean (s / 16) x w) A := fun x hx => by
    refine eventually_average_shift (isCompact_closedRing y s) (continuousOn_log hw hpos)
      (by linarith) (ys := id) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      (square_subset_ring hs hx.1 hx.2)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact square_subset_ring hs hz.1 hz.2
  have h2 : ContinuousOn (fun x => ringDensity s (x - y) * logMean (s / 16) x w) A :=
    ((continuous_ringDensity s).comp (continuous_id.sub continuous_const)).continuousOn.mul h1
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    (h2.integrableOn_compact hA)
  obtain ⟨h3, h4⟩ := ringDensity_support hs (left_ne_zero_of_mul hx)
  rw [← dist_eq_norm] at h3 h4
  exact ⟨h3.le, h4.le⟩

theorem integrable_ringDensity {s : ℝ} (hs : 0 < s) (y : Plane) :
    Integrable fun x => ringDensity s (x - y) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_ringDensity hs]
  exact one_ne_zero

theorem ringLogMean_const_mul {y : Plane} {s : ℝ} (hs : 0 < s) {w : Plane → ℝ}
    (hw : ContinuousOn w (closedRing y s)) (hpos : ∀ x ∈ closedRing y s, 0 < w x) {c : ℝ}
    (hc : 0 < c) : ringLogMean s y (fun x => c * w x) = Real.log c + ringLogMean s y w := by
  have h : ∀ x, ringDensity s (x - y) * logMean (s / 16) x (fun x => c * w x) =
      ringDensity s (x - y) * Real.log c + ringDensity s (x - y) * logMean (s / 16) x w :=
    fun x => by
      rw [← mul_add]
      exact ring_congr hs (fun x h1 h2 => logMean_const_mul (isCompact_closedRing y s) hw hpos hc
        (by linarith) (square_subset_ring hs h1 h2)) x
  rw [ringLogMean, ringLogMean, integral_congr_ae (ae_of_all _ h), integral_add
    ((integrable_ringDensity hs y).mul_const _) (integrable_ring hs hw hpos), integral_mul_const,
    integral_ringDensity hs, one_mul]

theorem tendsto_ringLogMean {V : Set Plane} (hV : IsOpen V) {y : Plane} {s : ℝ} (hs : 0 < s)
    (hKV : closedRing y s ⊆ V) {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ}
    (hw : ∀ n, ContinuousOn (w n) V ∧ ∀ x ∈ V, 0 < w n x) (h0 : ContinuousOn w₀ V)
    (hpos : ∀ x ∈ V, 0 < w₀ x) (h : TendstoLocallyUniformlyOn w w₀ atTop V) :
    Tendsto (fun n => ringLogMean s y (w n)) atTop (𝓝 (ringLogMean s y w₀)) := by
  have hK := isCompact_closedRing y s
  have i0 := integrable_ring hs (h0.mono hKV) fun x hx => hpos x (hKV hx)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_log_le hV hK hKV h0 hpos h (half_pos hε)] with n hn
  have i1 := integrable_ring hs ((hw n).1.mono hKV) fun x hx => (hw n).2 x (hKV hx)
  rw [Real.dist_eq, ringLogMean, ringLogMean, ← integral_sub i1 i0]
  refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
  have h1 : ∀ x, ‖ringDensity s (x - y) * logMean (s / 16) x (w n) -
      ringDensity s (x - y) * logMean (s / 16) x w₀‖ ≤ ringDensity s (x - y) * (ε / 2) := by
    intro x
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (ringDensity_nonneg _ _)]
    by_cases hz : ringDensity s (x - y) = 0
    · rw [hz, zero_mul, zero_mul]
    · obtain ⟨h3, h4⟩ := ringDensity_support hs hz
      rw [← dist_eq_norm] at h3 h4
      have hsq := square_subset_ring hs h3.le h4.le
      refine mul_le_mul_of_nonneg_left (abs_average_sub_le (by linarith)
        (integrableOn_square hK (continuousOn_log ((hw n).1.mono hKV) fun x hx =>
          (hw n).2 x (hKV hx)) hsq)
        (integrableOn_square hK (continuousOn_log (h0.mono hKV) fun x hx => hpos x (hKV hx)) hsq)
        fun x hx => hn x (hsq hx)) (ringDensity_nonneg _ _)
  refine (norm_integral_le_of_norm_le ((integrable_ringDensity hs y).mul_const _)
    (ae_of_all _ h1)).trans_eq ?_
  rw [integral_mul_const, integral_ringDensity hs, one_mul]

end DensitySup

end PlanarDrift
