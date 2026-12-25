-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! Squares and averages over squares: area, inclusions, the average over a smaller square, and
Lebesgue's theorem for squares which shrink to a point. Tools for `Bg.H1Lp` and `Bg.InteriorHolder`
(§10.1, §6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Hoelder

/-- A square is a product of two intervals. -/
theorem openSquare_eq_preimage (z : Plane) (l : ℝ) :
    openSquare z l = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i => Set.Ioo (z i - l / 2) (z i + l / 2)) := by
  ext x
  simp only [openSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo]
  refine forall_congr' fun i => ?_
  rw [abs_lt]
  change _ ↔ z i - l / 2 < x i ∧ x i < z i + l / 2
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The area of a square. -/
theorem volume_openSquare (z : Plane) (l : ℝ) :
    volume (openSquare z l) = ENNReal.ofReal l ^ 2 := by
  rw [openSquare_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp [sq]

theorem volume_real_openSquare (z : Plane) {l : ℝ} (hl : 0 ≤ l) :
    volume.real (openSquare z l) = l ^ 2 := by
  rw [Measure.real, volume_openSquare, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl]

/-- The integral over a square is the area times the average. -/
theorem setIntegral_eq_sq_mul {z : Plane} {l : ℝ} (hl : 0 < l) (f : Plane → ℝ) :
    ∫ x in openSquare z l, f x = l ^ 2 * ⨍ x in openSquare z l, f x := by
  rw [setAverage_eq, volume_real_openSquare z hl.le, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem openSquare_subset {w z : Plane} {s l : ℝ} (h : ∀ i, |w i - z i| ≤ (l - s) / 2) :
    openSquare w s ⊆ openSquare z l := fun x hx i => by
  have h1 := hx i
  have h2 := h i
  have h3 := abs_sub_le (x i) (w i) (z i)
  linarith

theorem openSquare_mono (z : Plane) {s l : ℝ} (h : s ≤ l) : openSquare z s ⊆ openSquare z l :=
  openSquare_subset fun i => by rw [sub_self, abs_zero]; linarith

theorem self_mem_openSquare (z : Plane) {l : ℝ} (hl : 0 < l) : z ∈ openSquare z l := fun i => by
  rw [sub_self, abs_zero]; linarith

theorem abs_apply_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- The square of the difference of the average over a subset and a constant. -/
theorem sq_setAverage_sub_le {A Q : Set Plane} (hAQ : A ⊆ Q)
    (hQ : volume Q ≠ ⊤) (hA0 : 0 < volume.real A) {u : Plane → ℝ} {c : ℝ}
    (hu : MemLp u 2 (volume.restrict Q)) :
    ((⨍ y in A, u y) - c) ^ 2 ≤ (volume.real A)⁻¹ * ∫ y in Q, (u y - c) ^ 2 := by
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hQ (measure_mono hAQ)
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ.lt_top⟩
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAt.lt_top⟩
  have huA := hu.mono_measure (Measure.restrict_mono hAQ le_rfl)
  have m := huA.sub (memLp_const c)
  have i1 : Integrable (fun y => u y - c) (volume.restrict A) := m.integrable (by simp)
  have i2 : Integrable (fun y => (u y - c) ^ 2) (volume.restrict A) := m.integrable_sq
  have hne : volume A ≠ 0 := fun h => by simp [Measure.real, h] at hA0
  have : NeZero (volume.restrict A) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have e : (⨍ y in A, u y) - c = ⨍ y in A, (u y - c) := by
    rw [setAverage_eq, setAverage_eq, integral_sub (huA.integrable (by simp)) (integrable_const c)]
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    field_simp
  have j : (⨍ y in A, (u y - c)) ^ 2 ≤ ⨍ y in A, (u y - c) ^ 2 := by
    exact (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le (by fun_prop) isClosed_univ
      (by simp) i1 i2
  rw [e]
  refine j.trans ?_
  rw [setAverage_eq, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set (hu.sub (memLp_const c)).integrable_sq
    (ae_of_all _ fun y => sq_nonneg _) hAQ.eventuallyLE

/-- Lebesgue's theorem for squares which shrink to a point and contain it. -/
theorem ae_tendsto_average_openSquare {f : Plane → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x : Plane, ∀ (w : ℝ → Plane) (l : ℝ), 0 < l → (∀ s, 0 < s → s ≤ l → x ∈ openSquare (w s) s) →
      Tendsto (fun s => ⨍ y in openSquare (w s) s, f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hf' : Integrable (fun a : Fin 2 → ℝ => f (WithLp.toLp 2 a)) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable hf
  have h2 := hv.quasiMeasurePreserving.ae
    (IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure (Fin 2 → ℝ)))
      hf'.locallyIntegrable 1)
  filter_upwards [h2] with x hx w l hl hw
  have t : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using half_pos hs
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ l := Ioc_mem_nhdsGT hl
  have := hx (fun s => WithLp.ofLp (w s)) (fun s => s / 2) t (by
    filter_upwards [hmem] with s hs
    rw [one_mul, Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
    exact fun i => by simpa [Real.dist_eq] using (hw s hs.1 hs.2 i).le)
  refine this.congr' ?_
  filter_upwards [hmem] with s hs
  have e : (univ.pi fun i => Ioo (w s i - s / 2) (w s i + s / 2)) =ᵐ[volume]
      Metric.closedBall (WithLp.ofLp (w s)) (s / 2) := by
    rw [closedBall_pi _ (by linarith)]
    simp_rw [Real.closedBall_eq_Icc]
    rw [volume_pi]
    exact Measure.pi_Ioo_ae_eq_pi_Icc
  rw [setAverage_congr e.symm, setAverage_eq, setAverage_eq, openSquare_eq_preimage]
  have h3 := hv.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun a : Fin 2 → ℝ => f (WithLp.toLp 2 a))
    (univ.pi fun i => Ioo (w s i - s / 2) (w s i + s / 2))
  have h4 := hv.measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet
    (s := univ.pi fun i => Ioo (w s i - s / 2) (w s i + s / 2))
  rw [Measure.real, Measure.real, h4, ← h3]
  rfl

end PlanarDrift.Hoelder
