module

public import PlanarDrift.Statements.Bg.ProbSums
import PlanarDrift.Bridge.Moments
import PlanarDrift.Proofs.Bg.Sums.Classes

/-! Target `Bg.ColoredMoments.Stmt`: moments of a sum with classes, node `b.rosenthal`, used at
§9.2 of the paper. Rosenthal's inequality for one class comes from `Bridge/Moments.lean`; the
classes are added by Minkowski's inequality and Fatou's lemma gives the infinite sum. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PlanarDrift

/-- Centering at most doubles the norm in `L^q`, `q ≥ 1`. -/
private theorem eLpNorm_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun ω => f ω - ∫ ω', f ω' ∂P) q P ≤ 2 * eLpNorm f q P := by
  have hm : ‖∫ ω, f ω ∂P‖ₑ ≤ eLpNorm f q P := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hf]
    exact eLpNorm_le_eLpNorm_of_exponent_le hq
  have h := eLpNorm_sub_le (μ := P) (f := f) (g := fun _ => ∫ ω', f ω' ∂P) (p := q) hq
  have hc : eLpNorm (fun _ : Ω => ∫ ω', f ω' ∂P) q P = ‖∫ ω', f ω' ∂P‖ₑ := by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' (IsProbabilityMeasure.ne_zero P),
      measure_univ, ENNReal.one_rpow, mul_one]
  rw [hc] at h
  rw [two_mul]
  exact h.trans (add_le_add le_rfl hm)

/-- `b.rosenthal`, §9.2. -/
theorem Bg.ColoredMoments.proof : Bg.ColoredMoments.Stmt := by
  intro q hq2 hqtop
  have hr : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq2
  have hqr : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqtop
  have hq1 : 1 ≤ q := one_le_two.trans hq2
  obtain ⟨A, hA0, hA⟩ := Bg.rosenthal_eLpNorm hr
  refine ⟨2 * A.toNNReal + 1, ?_⟩
  intro Ω ι κ _ _ _ _ P _ color X S hX hind hS
  classical
  set T := ∑' i, eLpNorm (X i) q P ^ 2 with hT
  by_cases htop : T = ∞
  · have hn : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
    have hC : ((2 * A.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (mul_ne_zero hC hn)]
    exact le_top
  have hfin : ∀ i, MemLp (X i) q P := by
    intro i
    refine memLp_iff.2 (lt_top_iff_ne_top.2 fun h => htop ?_)
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.le_tsum i))
    rw [h, ENNReal.top_pow two_ne_zero]
  set m : ι → ℝ := fun i => ∫ ω, X i ω ∂P with hm
  set Z : ι → Ω → ℝ := fun i ω => (hX i).mk (X i) ω - m i with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => (hX i).measurable_mk.sub_const _
  have hZae : ∀ i, Z i =ᵐ[P] fun ω => X i ω - m i := by
    intro i
    filter_upwards [(hX i).ae_eq_mk] with ω h
    simp only [hZ, ← h]
  have hZLp : ∀ i, MemLp (Z i) q P := fun i =>
    ((hfin i).sub (memLp_const (m i))).ae_eq (hZae i).symm
  have hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := by
    intro i
    rw [integral_congr_ae (hZae i),
      integral_sub ((hfin i).integrable hq1) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hZn : ∀ i, eLpNorm (Z i) q P ≤ 2 * eLpNorm (X i) q P := fun i => by
    rw [eLpNorm_congr_ae (hZae i)]
    exact eLpNorm_sub_integral_le (hX i).aestronglyMeasurable hq1
  have hZind : ∀ c, iIndepFun (fun i : {i // color i = c} => Z i) P := by
    intro c
    have h : iIndepFun (fun i : {i // color i = c} => (hX i).mk (X i)) P :=
      (hind c).congr fun i => (hX i).ae_eq_mk
    exact h.comp (fun i x => x - m i) fun i => measurable_id.sub_const _
  have hfinite : ∀ s : Finset ι, eLpNorm (fun ω => ∑ i ∈ s, Z i ω) q P ≤
      (2 * A.toNNReal + 1 : ℝ≥0) * Fintype.card κ * T ^ (1 / 2 : ℝ) := by
    intro s
    have hsplit : (fun ω => ∑ i ∈ s, Z i ω) =
        ∑ c, fun ω => ∑ i ∈ s.subtype (fun i => color i = c), Z i ω := by
      funext ω
      rw [Finset.sum_apply]
      exact BgSums.sum_eq_sum_classes color s fun i => Z i ω
    have hclass : ∀ c, eLpNorm (fun ω => ∑ i ∈ s.subtype (fun i => color i = c), Z i ω) q P ≤
        ENNReal.ofReal A * (2 * T ^ (1 / 2 : ℝ)) := by
      intro c
      have h := hA Ω {i // color i = c} P (fun i => Z i) (s.subtype fun i => color i = c)
        (hZind c) (fun i => hZm i) (fun i _ => by rw [hqr]; exact hZLp i) (fun i _ => hZ0 i)
      rw [hqr] at h
      refine h.trans (mul_le_mul le_rfl ?_ zero_le zero_le)
      have hsq : ∑ i ∈ s.subtype (fun i => color i = c), eLpNorm (Z i) q P ^ 2 ≤
          2 ^ 2 * T := by
        calc ∑ i ∈ s.subtype (fun i => color i = c), eLpNorm (Z i) q P ^ 2
            ≤ ∑ i ∈ s.subtype (fun i => color i = c), (2 * eLpNorm (X i) q P) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ zero_le (hZn i) 2
          _ = 2 ^ 2 * ∑ i ∈ s.subtype (fun i => color i = c), eLpNorm (X i) q P ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]
          _ ≤ 2 ^ 2 * T := by
              refine mul_le_mul le_rfl ?_ zero_le zero_le
              rw [Finset.sum_subtype_eq_sum_filter (fun i => eLpNorm (X i) q P ^ 2)]
              exact ENNReal.sum_le_tsum _
      refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
      norm_num
    rw [hsplit]
    refine (eLpNorm_sum_le hq1).trans ?_
    refine (Finset.sum_le_sum fun c _ => hclass c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hC : ENNReal.ofReal A * 2 ≤ ((2 * A.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [mul_comm]
      push_cast
      exact le_self_add
    calc (Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal A * (2 * T ^ (1 / 2 : ℝ)))
        = (ENNReal.ofReal A * 2) * Fintype.card κ * T ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hC le_rfl zero_le zero_le) le_rfl zero_le zero_le
  obtain ⟨v, hv⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ v n, Z i ω) atTop (𝓝 (S ω)) := by
    filter_upwards [hS, ae_all_iff.2 hZae] with ω h hZω
    have h' : HasSum (fun i => Z i ω) (S ω) := by
      simpa only [hZω] using h
    exact (show Tendsto (fun s : Finset ι => ∑ i ∈ s, Z i ω) atTop (𝓝 (S ω)) from h').comp hv
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => ∑ i ∈ v n, Z i ω) P := fun n =>
    (Finset.measurable_sum (v n) fun i _ => hZm i).aestronglyMeasurable
  have hSm : AEStronglyMeasurable S P := aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas S hSm hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hfinite (v n))

end PlanarDrift

end
