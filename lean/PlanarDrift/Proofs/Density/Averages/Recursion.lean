module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! One step of the recursion for the moments in Step 3 of the proof of Lemma 10.4, §10.3,
for random variables on any probability space. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.DensAv

variable {Ω ι : Type*}

/-- The deterministic part of the step. -/
lemma rpow_le_of_subdivision {Z : Finset ι} {far : ι → ι → Prop}
    [DecidablePred fun x : ι × ι => far x.1 x.2] {q : ℝ} (hq : 1 ≤ q)
    {Y : ι → ℝ≥0∞} {X a c : ℝ≥0∞}
    (h : ∀ A M' : ℝ≥0∞, (∀ i ∈ Z, Y i ≤ A) →
      (∀ i ∈ Z, ∀ j ∈ Z, far i j → min (Y i) (Y j) ≤ M') → X ≤ a * A + c * M') :
    X ^ q ≤ 2 ^ q * a ^ q * ∑ i ∈ Z, Y i ^ q + 2 ^ q * c ^ q *
      (∑ x ∈ (Z ×ˢ Z).filter fun x => far x.1 x.2, Y x.1 ^ q * Y x.2 ^ q) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have h1 := h ((∑ i ∈ Z, Y i ^ q) ^ (1 / q))
    ((∑ x ∈ (Z ×ˢ Z).filter fun x => far x.1 x.2, Y x.1 ^ q * Y x.2 ^ q) ^ (1 / 2 * (1 / q)))
    (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · refine (ENNReal.rpow_le_rpow h1 hq0.le).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq).trans ?_)
    have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≤ 2 ^ q :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc (1 / 2 : ℝ), one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one, mul_one, mul_add, ← mul_assoc, ← mul_assoc]
    gcongr
  · calc Y i = (Y i ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun i => Y i ^ q) (fun _ _ => zero_le) hi
  · set m := min (Y i) (Y j)
    calc m = (m ^ q * m ^ q) ^ (1 / 2 * (1 / q)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hq0.le hq0.le, ← ENNReal.rpow_mul]
          rw [show (q + q) * (1 / 2 * (1 / q)) = 1 by field_simp; norm_num, ENNReal.rpow_one]
      _ ≤ (Y i ^ q * Y j ^ q) ^ (1 / 2 * (1 / q)) := by
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun x : ι × ι => Y x.1 ^ q * Y x.2 ^ q)
            (a := (i, j)) (fun _ _ => zero_le) (by simp [hi, hj, hij])

/-- One step of the recursion. -/
theorem lintegral_rpow_le_of_subdivision [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Finset ι}
    {far : ι → ι → Prop} {q : ℝ} (hq : 1 ≤ q) {X : Ω → ℝ≥0∞} {Y : ι → Ω → ℝ≥0∞}
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i)) {a c T m ε : ℝ≥0∞}
    (h : ∀ ω, ∀ A M' : ℝ≥0∞, (∀ i ∈ Z, Y i ω ≤ A) →
      (∀ i ∈ Z, ∀ j ∈ Z, far i j → min (Y i ω) (Y j ω) ≤ M') → X ω ≤ a * A + c * M')
    (hT : μ {ω | T < X ω} ≤ ε) (hm : ∀ i ∈ Z, ∫⁻ ω, Y i ω ^ q ∂μ ≤ m)
    (hind : ∀ i ∈ Z, ∀ j ∈ Z, far i j →
      ∫⁻ ω, Y i ω ^ q * Y j ω ^ q ∂μ = (∫⁻ ω, Y i ω ^ q ∂μ) * ∫⁻ ω, Y j ω ^ q ∂μ) :
    ∫⁻ ω, X ω ^ q ∂μ ≤ T ^ q + 2 ^ q * a ^ q * (Z.card * m) +
      2 ^ q * c ^ q * (ε ^ (1 / 2 : ℝ) * (Z.card * m)) := by
  classical
  have hq0 : 0 < q := by linarith
  have hYq := fun i => (hY i).pow_const q
  set bad := {ω | T < X ω} with hbad
  have hbadm : MeasurableSet bad := measurableSet_lt measurable_const hX
  set S : Ω → ℝ≥0∞ := fun ω => ∑ i ∈ Z, Y i ω ^ q with hS
  set W : Ω → ℝ≥0∞ := fun ω => ∑ x ∈ (Z ×ˢ Z).filter fun x => far x.1 x.2,
    Y x.1 ω ^ q * Y x.2 ω ^ q with hW
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => hYq i
  have hWm : Measurable W := Finset.measurable_fun_sum _ fun x _ => (hYq x.1).mul (hYq x.2)
  have hWh : Measurable fun ω => W ω ^ (1 / 2 : ℝ) := hWm.pow_const _
  have hS1 : ∫⁻ ω, S ω ∂μ ≤ Z.card * m := by
    rw [hS, lintegral_finsetSum _ fun i _ => hYq i, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hm
  have hW1 : ∫⁻ ω, W ω ∂μ ≤ (Z.card * m) ^ (2 : ℝ) := by
    rw [hW, lintegral_finsetSum _ fun x _ => (hYq x.1).mul (hYq x.2)]
    calc _ ≤ ∑ x ∈ (Z ×ˢ Z).filter fun x => far x.1 x.2, m * m := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx1
          rw [hind _ h1 _ h2 hx2]
          exact mul_le_mul' (hm _ h1) (hm _ h2)
      _ ≤ ∑ x ∈ Z ×ˢ Z, m * m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, ENNReal.rpow_two]
          push_cast; ring
  have hW2 : ∫⁻ ω, bad.indicator (fun _ => 1) ω * W ω ^ (1 / 2 : ℝ) ∂μ ≤
      ε ^ (1 / 2 : ℝ) * (Z.card * m) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := bad.indicator fun _ => 1) (g := fun ω => W ω ^ (1 / 2 : ℝ))
      (measurable_const.indicator hbadm).aemeasurable hWh.aemeasurable
    refine h1.trans ?_
    have e1 : ∀ ω, (bad.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) =
        bad.indicator (fun _ => 1) ω := fun ω => by
      by_cases hω : ω ∈ bad <;> simp [hω]
    have e2 : ∀ ω, (W ω ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = W ω := fun ω => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp only [e1, e2]
    rw [lintegral_indicator_const hbadm, one_mul]
    refine mul_le_mul' (ENNReal.rpow_le_rpow hT (by norm_num)) ?_
    refine (ENNReal.rpow_le_rpow hW1 (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul]; norm_num
  have hpt : ∀ ω, X ω ^ q ≤ T ^ q + 2 ^ q * a ^ q * S ω +
      2 ^ q * c ^ q * (bad.indicator (fun _ => 1) ω * W ω ^ (1 / 2 : ℝ)) := fun ω => by
    by_cases hω : ω ∈ bad
    · rw [indicator_of_mem hω, one_mul, add_assoc]
      exact (rpow_le_of_subdivision hq (h ω)).trans le_add_self
    · rw [add_assoc]
      exact (ENNReal.rpow_le_rpow (not_lt.1 hω) hq0.le).trans le_self_add
  calc _ ≤ _ := lintegral_mono hpt
    _ = T ^ q + 2 ^ q * a ^ q * ∫⁻ ω, S ω ∂μ + 2 ^ q * c ^ q *
        ∫⁻ ω, bad.indicator (fun _ => 1) ω * W ω ^ (1 / 2 : ℝ) ∂μ := by
        have hI : Measurable fun ω => bad.indicator (fun _ => (1 : ℝ≥0∞)) ω * W ω ^ (1 / 2 : ℝ) :=
          (measurable_const.indicator hbadm).mul hWh
        rw [lintegral_add_left ((hSm.const_mul _).const_add _),
          lintegral_add_left measurable_const, lintegral_const_mul _ hSm,
          lintegral_const_mul _ hI, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

end PlanarDrift.DensAv
