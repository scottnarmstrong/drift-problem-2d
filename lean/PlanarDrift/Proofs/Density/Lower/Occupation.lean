module

public import PlanarDrift.Proofs.Density.Lower.Tubes
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Statements.Model.Killed
public import PlanarDrift.Proofs.Model.KilledB.Affine

/-! The occupation bound (10.6), §10.1: the duality of `𝖦` and `𝖦*`, and the bound
from below for the average of `𝖦* 1_{K'}` over `B_d(x)` if the event `𝒲_d(x)` holds. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensLower

variable {η d D γ : ℝ} {b : Plane → Plane} {x : Plane} {S A : Set Plane}

theorem memLp_indicator {q : ℝ≥0∞} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (U : Set Plane) : MemLp (S.indicator (1 : Plane → ℝ)) q (volume.restrict U) :=
  memLp_indicator_const q hS (1 : ℝ)
    (Or.inr (((Measure.restrict_apply_le U S).trans_lt hb.measure_lt_top).ne))

theorem killedAdjoint_nonneg (U : Set Plane) {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Plane) :
    0 ≤ killedAdjoint U η b 0 f y :=
  integral_nonneg fun z => mul_nonneg ENNReal.toReal_nonneg (hf z)

/-- Duality, §10.1: `∫_A 𝖦* 1_S = ∫_S 𝖦 1_A` in a disk. -/
theorem lintegral_killedAdjoint (hK : Killed.Kernel.Stmt) (hA : Killed.Adjoint.Stmt) (hD : 0 < D)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) (hAm : MeasurableSet A) :
    ∫⁻ y in A, ENNReal.ofReal (killedAdjoint (ball x D) η b 0 (S.indicator 1) y) =
      ∫⁻ z in S, killedGreen (ball x D) η b 0 z A := by
  obtain ⟨C, hC⟩ := hK (|η| * D)
  obtain ⟨h1, -, h2, -⟩ := hC (ball x D) x D η 0 b isOpen_ball Subset.rfl hD le_rfl le_rfl hb hb1
  have h3 := (hA (ball x D) η 0 b isOpen_ball (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _
    (memLp_indicator hS hSb _)).1
  have e : ∀ y, ENNReal.ofReal (killedAdjoint (ball x D) η b 0 (S.indicator 1) y) =
      ∫⁻ z in S, killedDensity (ball x D) η b 0 z y := fun y => by
    rw [killedAdjoint, ofReal_integral_eq_lintegral_ofReal (h3 y) (Filter.Eventually.of_forall
      fun z => mul_nonneg ENNReal.toReal_nonneg (indicator_nonneg (fun _ _ => zero_le_one) z)),
      ← lintegral_indicator hS]
    have hne : ∀ᵐ z : Plane, z ≠ y := by
      rw [ae_iff]; simp
    refine lintegral_congr_ae (hne.mono fun z hz => ?_)
    have h4 : killedDensity (ball x D) η b 0 z y ≠ ⊤ :=
      ((h2 z y hz).trans_lt ENNReal.ofReal_lt_top).ne
    by_cases hzS : z ∈ S
    · simp [hzS, h4]
    · simp [hzS]
  simp only [e]
  rw [lintegral_lintegral_swap (f := fun y z => killedDensity (ball x D) η b 0 z y)
    (h1.comp measurable_swap).aemeasurable]
  exact lintegral_congr fun z => (withDensity_apply _ hAm).symm

theorem killedGreen_mono {U V : Set Plane} (h : U ⊆ V) (z : Plane) :
    killedGreen U η b 0 z ≤ killedGreen V η b 0 z :=
  withDensity_mono (Filter.Eventually.of_forall fun y => killedDensity_mono h z y)

theorem tubeTarget_subset_ball (d : ℝ) (hd : 0 < d) (x : Plane) : tubeTarget d x ⊆ ball x d := by
  refine ball_subset_ball' ?_
  rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  linarith

theorem volume_real_ball_pos (x : Plane) (hd : 0 < d) : 0 < volume.real (ball x d) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hd).ne' measure_ball_lt_top.ne

theorem volume_real_tubeStart (d : ℝ) (x : Plane) :
    volume.real (tubeStart d x) = volume.real (ball x d) / 256 := by
  have h := Measure.addHaar_ball_mul_of_pos (volume : Measure Plane)
    (x + EuclideanSpace.single 0 (4 * d)) (by norm_num : (0 : ℝ) < 1 / 16) d
  rw [tubeStart, show d / 16 = 1 / 16 * d by ring, Measure.real, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Measure.real,
    Measure.addHaar_ball_center _ x]
  ring

/-- (10.6), §10.1, for the average over `B_d(x)`. -/
theorem occupation_le (hK : Killed.Kernel.Stmt) (hA : Killed.Adjoint.Stmt) (hd : 0 < d)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hγ : 0 < γ)
    (hW : ∀ y ∈ tubeStart d x, γ ≤ tubeTime η b d x y) :
    γ * d ^ 2 / 256 ≤
      ⨍ y in ball x d, killedAdjoint (ball x (8 * d)) η b 0 ((tubeStart d x).indicator 1) y := by
  set f := killedAdjoint (ball x (8 * d)) η b 0 ((tubeStart d x).indicator 1) with hf
  have hf0 : ∀ y, 0 ≤ f y := killedAdjoint_nonneg _ (indicator_nonneg fun _ _ => zero_le_one)
  have hS : MeasurableSet (tubeStart d x) := isOpen_ball.measurableSet
  have hSb : Bornology.IsBounded (tubeStart d x) := isBounded_ball
  obtain ⟨-, -, -, p, hp, -⟩ := hA (ball x (8 * d)) η 0 b isOpen_ball
    (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _ (memLp_indicator hS hSb _)
  have hfi : IntegrableOn f (ball x d) := by
    have : IsFiniteMeasure (volume.restrict (ball x (8 * d))) :=
      ⟨by simpa using measure_ball_lt_top (μ := (volume : Measure Plane)) (x := x) (r := 8 * d)⟩
    have h : IntegrableOn f (ball x (8 * d)) := hp.memLp.integrable one_le_two
    exact h.mono_set (ball_subset_ball (by linarith))
  have hV := volume_real_ball_pos x hd
  have h1 : ENNReal.ofReal (γ * d ^ 2 * volume.real (tubeStart d x)) ≤
      ENNReal.ofReal (∫ y in ball x d, f y) := by
    calc ENNReal.ofReal (γ * d ^ 2 * volume.real (tubeStart d x))
        = ∫⁻ _ in tubeStart d x, ENNReal.ofReal (γ * d ^ 2) := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), Measure.real,
            ENNReal.ofReal_toReal hSb.measure_lt_top.ne]
      _ ≤ ∫⁻ z in tubeStart d x, killedGreen (ball x (8 * d)) η b 0 z (tubeTarget d x) := by
          refine setLIntegral_mono' hS fun z hz => ?_
          refine le_trans ?_ (killedGreen_mono (tubeDomain_subset_ball hd x) z _)
          have h := hW z hz
          rw [tubeTime, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
          exact ENNReal.ofReal_le_of_le_toReal h
      _ = ∫⁻ y in tubeTarget d x, ENNReal.ofReal (f y) :=
          (lintegral_killedAdjoint hK hA (by linarith) hb hb1 hS hSb isOpen_ball.measurableSet).symm
      _ ≤ ∫⁻ y in ball x d, ENNReal.ofReal (f y) :=
          lintegral_mono_set (tubeTarget_subset_ball d hd x)
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hfi
          (Filter.Eventually.of_forall hf0)).symm
  have h2 := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_ball
    fun y _ => hf0 y)).1 h1
  rw [volume_real_tubeStart] at h2
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hV]
  linarith

end PlanarDrift.DensLower
