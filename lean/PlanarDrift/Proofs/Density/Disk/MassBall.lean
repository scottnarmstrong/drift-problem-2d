module

public import PlanarDrift.Proofs.Bg.Hoelder.Square
public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Density.Disk.Truncation
public import PlanarDrift.Proofs.Model.KilledB.Basic
public import PlanarDrift.Proofs.Model.KilledB.Order
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Proofs.Closing.Model1

/-! The target `Density.MassBall`, §10.2: by duality the mass of the density in `B_r(x)` is the
integral over the starting points of the probability to end in `B_r(x)`. The plane is covered by
the squares of side `r` with centres `x + (r/2) z`, `z ∈ ℤ²`, and the probabilities decay like
`e^{-c|z|}` by p.displacement. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensityDisk

open KilledB

/-- The centres of the squares. -/
noncomputable def centre (x : Plane) (r : ℝ) (z : Fin 2 → ℤ) : Plane :=
  x + (r / 2) • latticePoint z

private theorem exists_mem_square (x y : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ z, y ∈ openSquare (centre x r z) r := by
  refine ⟨fun i => round ((y i - x i) / (r / 2)), fun i => ?_⟩
  have h := abs_sub_round ((y i - x i) / (r / 2))
  have e : y i - centre x r (fun i => round ((y i - x i) / (r / 2))) i =
      r / 2 * ((y i - x i) / (r / 2) - round ((y i - x i) / (r / 2))) := by
    simp only [centre, latticePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (half_pos hr)]
  nlinarith

private theorem dist_centre {x y : Plane} {r : ℝ} (hr : 0 < r) {z : Fin 2 → ℤ}
    (hy : y ∈ openSquare (centre x r z) r) : (‖latticePoint z‖ / 2 - 1) * r ≤ dist y x := by
  have h1 : dist (centre x r z) x = r / 2 * ‖latticePoint z‖ := by
    rw [centre, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
  have h2 : dist y (centre x r z) ≤ r := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hr.le, Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
    have h0 := abs_lt.1 (hy 0)
    have h1 := abs_lt.1 (hy 1)
    nlinarith
  have h3 := dist_triangle_left (centre x r z) x y
  linarith

/-- The particle which ends in `B_r(x)` leaves the disk with the radius `|y - x| - r` around its
starting point `y`. -/
theorem law_ball_le (hS : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt) {η r s : ℝ}
    {b : Plane → Plane} (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {x y : Plane}
    (h : s + r ≤ dist y x) :
    resolventLaw η b r y (ball x r) ≤ ENNReal.ofReal (exitProb (ball y s) η b r y) := by
  have hP := isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 y
  have hF := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 (ball y s) y
  have hdisj : Disjoint (ball x r) (ball y s) := by
    refine ball_disjoint_ball ?_
    rw [dist_comm x y]; linarith
  have h1 : killedLaw (ball y s) η b r y univ ≤ resolventLaw η b r y (ball y s) := by
    have h2 : killedLaw (ball y s) η b r y (ball y s)ᶜ = 0 := by
      rw [killedLaw, Measure.smul_apply, killedGreen_compl hS isOpen_ball
        (.inl (by positivity)) hb hb1, smul_zero]
    calc _ = killedLaw (ball y s) η b r y (ball y s) +
          killedLaw (ball y s) η b r y (ball y s)ᶜ :=
          (measure_add_measure_compl measurableSet_ball).symm
      _ ≤ _ := by rw [h2, add_zero]; exact killedLaw_le_resolventLaw _ r y _
  have h2 : resolventLaw η b r y (ball x r) + killedLaw (ball y s) η b r y univ ≤ 1 :=
    calc _ ≤ resolventLaw η b r y (ball x r) + resolventLaw η b r y (ball y s) := by gcongr
      _ = resolventLaw η b r y (ball x r ∪ ball y s) :=
          (measure_union hdisj measurableSet_ball).symm
      _ ≤ 1 := prob_le_one
  rw [exitProb, ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
    ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) h2

/-- The moment of a sum of random variables with values in `[0,1]` whose means are summable with a
weight. -/
theorem lintegral_tsum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
    {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) (h1 : ∀ i ω, F i ω ≤ 1) {p : ℝ} (hp : 1 ≤ p)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∫⁻ ω, (∑' i, F i ω) ^ p ∂μ ≤ (∑' i, ENNReal.ofReal (a i)) ^ p *
      ∑' i, ENNReal.ofReal ((a i)⁻¹ ^ p) * ∫⁻ ω, F i ω ∂μ := by
  have hp0 : 0 < p := by linarith
  have key : ∀ ω, (∑' i, F i ω) ^ p ≤ (∑' i, ENNReal.ofReal (a i)) ^ p *
      ∑' i, ENNReal.ofReal ((a i)⁻¹ ^ p) * F i ω := fun ω => by
    set S := ∑' i, ENNReal.ofReal ((a i)⁻¹ ^ p) * F i ω with hS
    have h2 : ∀ i, F i ω ≤ ENNReal.ofReal (a i) * S ^ (1 / p) := fun i => by
      have h3 : (ENNReal.ofReal (a i)⁻¹ * F i ω) ^ p ≤ S := by
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (ha i).le) hp0.le]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_self_of_le_one (h1 i ω) hp)
      have h4 : ENNReal.ofReal (a i)⁻¹ * F i ω ≤ S ^ (1 / p) := by
        rw [one_div]
        exact (ENNReal.le_rpow_inv_iff hp0).2 h3
      calc F i ω = ENNReal.ofReal (a i) * (ENNReal.ofReal (a i)⁻¹ * F i ω) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (ha i).le, mul_inv_cancel₀ (ha i).ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl h4
    calc _ ≤ ((∑' i, ENNReal.ofReal (a i)) * S ^ (1 / p)) ^ p := by
          rw [← ENNReal.tsum_mul_right]
          exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum h2) hp0.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
            inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  refine (lintegral_mono key).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (Measurable.tsum fun i => (hF i).const_mul _),
    lintegral_tsum fun i => ((hF i).const_mul _).aemeasurable]
  simp only [lintegral_const_mul _ (hF _)]

/-- The average of the density over the disk is at most a sum of probabilities. -/
theorem average_density_le (hS : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt)
    (hD : Gauge.Duality.Stmt) (hG : Gauge.Density.Stmt) {η r : ℝ} {b : Plane → Plane} (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {x : Plane}
    {F : (Fin 2 → ℤ) → ℝ≥0∞} (hF : ∀ z, 6 ≤ ‖latticePoint z‖ → ∀ y ∈ openSquare (centre x r z) r,
      ENNReal.ofReal (exitProb (ball y ((‖latticePoint z‖ / 2 - 2) * r)) η b r y) ≤ F z)
    (hF1 : ∀ z, ‖latticePoint z‖ < 6 → F z = 1) :
    0 ≤ ⨍ y in ball x r, density η b r y ∧
      ENNReal.ofReal (⨍ y in ball x r, density η b r y) ≤ ∑' z, F z := by
  obtain ⟨C, hC1, hG⟩ := hG (η * r)
  obtain ⟨hρc, hρb, -⟩ := hG η r b hη hr le_rfl hb hb1
  have hρ0 : ∀ y, 0 ≤ density η b r y := fun y =>
    (inv_nonneg.2 (zero_le_one.trans hC1)).trans (hρb y).1
  have hρi : IntegrableOn (density η b r) (ball x r) :=
    (hρc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hI : 0 ≤ ∫ y in ball x r, density η b r y := integral_nonneg fun y => hρ0 y
  have hV : 0 < volume.real (ball x r) := by rw [volume_real_ball x hr.le]; positivity
  rw [setAverage_eq, smul_eq_mul]
  refine ⟨mul_nonneg (by positivity) hI, ?_⟩
  have h1 : ENNReal.ofReal (∫ y in ball x r, density η b r y) =
      ∫⁻ y, resolventLaw η b r y (ball x r) := by
    have h2 := (hD η r b hη hr hb hb1).1 ((ball x r).indicator 1)
      (measurable_one.indicator measurableSet_ball)
    simp only [lintegral_indicator_one measurableSet_ball] at h2
    rw [h2, ofReal_integral_eq_lintegral_ofReal hρi (.of_forall hρ0),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball x r
    · simp [hy]
    · simp [hy]
  have h2 : ∀ z, ∀ y ∈ openSquare (centre x r z) r, resolventLaw η b r y (ball x r) ≤ F z := by
    intro z y hy
    rcases lt_or_ge ‖latticePoint z‖ 6 with h | h
    · have hP := isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 y
      rw [hF1 z h]
      exact prob_le_one
    · refine (law_ball_le hS hL hr hb hb1 ?_).trans (hF z h y hy)
      have := dist_centre hr hy
      linarith
  have h3 : ∫⁻ y, resolventLaw η b r y (ball x r) ≤ ENNReal.ofReal (r ^ 2) * ∑' z, F z := by
    have hU : ⋃ z, openSquare (centre x r z) r = univ :=
      eq_univ_of_forall fun y => mem_iUnion.2 (exists_mem_square x y hr)
    calc _ = ∫⁻ y in ⋃ z, openSquare (centre x r z) r, resolventLaw η b r y (ball x r) := by
          rw [hU, Measure.restrict_univ]
      _ ≤ ∑' z, ∫⁻ y in openSquare (centre x r z) r, resolventLaw η b r y (ball x r) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' z, ENNReal.ofReal (r ^ 2) * F z := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          refine (setLIntegral_mono measurable_const (h2 z)).trans (le_of_eq ?_)
          rw [setLIntegral_const, Hoelder.volume_openSquare, ENNReal.ofReal_pow hr.le, mul_comm]
      _ = _ := ENNReal.tsum_mul_left
  rw [ENNReal.ofReal_mul (by positivity), h1]
  calc _ ≤ ENNReal.ofReal (volume.real (ball x r))⁻¹ *
        (ENNReal.ofReal (r ^ 2) * ∑' z, F z) := by gcongr
    _ = ENNReal.ofReal ((volume.real (ball x r))⁻¹ * r ^ 2) * ∑' z, F z := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ 1 * ∑' z, F z := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hV, mul_one, volume_real_ball x hr.le]
        have := Real.pi_gt_three
        nlinarith [sq_nonneg r]
    _ = _ := one_mul _

end DensityDisk

open DensityDisk

theorem Density.MassBall.proof_of (hS : Killed.Solves.Stmt) (hF : Flow.Displacement.Stmt) :
    Density.MassBall.Stmt := by
  intro μ _ Q hQ p hp
  obtain ⟨C, c, P₀, hc, h₀⟩ := hF μ Q hQ
  have hp0 : 0 < p := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c / (4 * p) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨a, ha⟩ : ∃ a : (Fin 2 → ℤ) → ℝ, a = fun z => Real.exp (-(κ * ‖latticePoint z‖)) :=
    ⟨_, rfl⟩
  have ha0 : ∀ z, 0 < a z := fun z => by rw [ha]; exact Real.exp_pos _
  obtain ⟨D, hDC, hDe⟩ : ∃ D : ℝ, C * Real.exp (2 * c) ≤ D ∧ Real.exp (3 * c) ≤ D :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hDe
  have sA : ∑' z, ENNReal.ofReal (a z) ≠ ∞ := by
    rw [ha]; exact (LatticeBg.summable_exp hκ0).tsum_ofReal_ne_top
  have sB : ∑' z : Fin 2 → ℤ, ENNReal.ofReal (D * Real.exp (-(c / 4 * ‖latticePoint z‖))) ≠ ∞ :=
    ((LatticeBg.summable_exp (by positivity : 0 < c / 4)).mul_left D).tsum_ofReal_ne_top
  obtain ⟨G, hG'⟩ : ∃ G, G = (∑' z, ENNReal.ofReal (a z)) ^ p *
    ∑' z : Fin 2 → ℤ, ENNReal.ofReal (D * Real.exp (-(c / 4 * ‖latticePoint z‖))) := ⟨_, rfl⟩
  have hGt : G ≠ ∞ := by
    rw [hG']; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le sA) sB
  refine ⟨G.toReal, P₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₀, hη₀, h₀⟩ := h₀ Cst P hCst hP
  refine ⟨η₀, hη₀, fun η hη R hR hI r hr x => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr.1
  have h1 : ∀ z : Fin 2 → ℤ, ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
      (∀ b : Drift, 6 ≤ ‖latticePoint z‖ → ∀ y ∈ openSquare (centre x r z) r,
        ENNReal.ofReal (exitProb (ball y ((‖latticePoint z‖ / 2 - 2) * r)) η b r y) ≤ F b) ∧
      (∀ b, ‖latticePoint z‖ < 6 → F b = 1) ∧
      ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (D * Real.exp (-(c / 2 * ‖latticePoint z‖))) := by
    intro z
    rcases lt_or_ge ‖latticePoint z‖ 6 with h | h
    · refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl, fun _ h' => absurd h h'.not_gt,
        fun _ _ => rfl, ?_⟩
      rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = Real.exp (3 * c) * Real.exp (-(3 * c)) := by
            rw [← Real.exp_add]; simp
        _ ≤ D * Real.exp (-(c / 2 * ‖latticePoint z‖)) := by
            refine mul_le_mul hDe (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hD0.le
            nlinarith
    · obtain ⟨F, h2, h3, h4, h5⟩ := h₀ η hη R hR hI r hr (‖latticePoint z‖ / 2 - 2)
        (by linarith) (centre x r z)
      refine ⟨F, h2, h3, fun b _ => h4 b, fun _ h' => absurd h h'.not_ge,
        h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      calc _ = C * Real.exp (2 * c) * Real.exp (-(c / 2 * ‖latticePoint z‖)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr
  choose F hFm hF1 hFe hF6 hFi using h1
  have h2 : ∀ b : Drift, ENNReal.ofReal ((⨍ y in ball x r, density η b r y) ^ p) ≤
      (∑' z, F z b) ^ p := fun b => by
    obtain ⟨h3, h4⟩ := average_density_le (x := x) (F := fun z => F z b) hS
      Resolvent.Law.proof Gauge.Duality.proof Gauge.Density.proof hη.1.le hr0
      b.measurable_coe b.norm_value_le (fun z => hFe z b) (fun z => hF6 z b)
    rw [← ENNReal.ofReal_rpow_of_nonneg h3 hp0.le]
    exact ENNReal.rpow_le_rpow h4 hp0.le
  refine (lintegral_mono h2).trans ((lintegral_tsum_rpow_le hFm hF1 hp ha0).trans ?_)
  rw [ENNReal.ofReal_toReal hGt, hG']
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun z => ?_)
  refine (mul_le_mul' le_rfl (hFi z)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 (ha0 z).le) p), ha]
  congr 1
  rw [← Real.exp_neg, neg_neg, ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
  congr 2
  rw [hκ]
  field_simp
  ring

end PlanarDrift
