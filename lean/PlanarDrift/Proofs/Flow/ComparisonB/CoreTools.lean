module

public import PlanarDrift.Proofs.Bg.Hoelder.Cut
public import PlanarDrift.Proofs.Flow.ComparisonB.Near
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Close.Stmt`, §7.7: the cut-off function at the distance `1/g`, bounds of `𝖧w`,
the regularity of `𝖯_θ N`, and the dependence of the local difference on the function in the square
only. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowClose

theorem exists_cutoff : ∃ X : ℝ, 1 ≤ X ∧ ∀ G : ℝ, 1 ≤ G → ∃ φ : Plane → ℝ, ContDiff ℝ 1 φ ∧
    (∀ x, |φ x| ≤ X ∧ ‖fderiv ℝ φ x‖ ≤ X) ∧ (∀ x, |φ x| ≤ 1) ∧ (∀ x, ‖x‖ ≤ 3 / 2 * G → φ x = 1) ∧
    ∀ x, φ x ≠ 0 → ‖x‖ ≤ 3 * G := by
  obtain ⟨K, hK, H⟩ := Hoelder.exists_cutoff
  refine ⟨max 1 K, le_max_left _ _, fun G hG => ?_⟩
  obtain ⟨φ, h1, h2, h3, -, h5⟩ := H 0 (3 * G) (4 * G) (by linarith) (by linarith)
  have h6 : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2
  refine ⟨φ, h1.contDiff.of_le (by exact_mod_cast le_top), fun x => ⟨(h6 x).trans (le_max_left _ _),
    ?_⟩, h6, fun x hx => h3 x fun i => ?_, fun x hx => ?_⟩
  · rw [← Basic.norm_gradient_eq]
    refine (h5 x).trans (le_trans ?_ (le_max_right _ _))
    rw [show 4 * G - 3 * G = G by ring]
    exact div_le_self hK.le hG
  · have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  · have h7 : x ∈ openSquare 0 (4 * G) := by
      by_contra h
      exact hx (h1.eq_zero_of_notMem h)
    have a0 := h7 0
    have a1 := h7 1
    simp only [PiLp.zero_apply, sub_zero] at a0 a1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The free resolvent of a bounded function. -/
theorem exists_free_smooth : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ Q : ℝ) (w : Plane → ℝ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → Measurable w → (∀ x, |w x| ≤ Q) →
    ContDiff ℝ 1 (resolventMean 0 0 (√σ) w) ∧ ∀ x, |resolventMean 0 0 (√σ) w x| ≤ C * Q ∧
      ‖∇ (resolventMean 0 0 (√σ) w) x‖ ≤ C * Q := by
  obtain ⟨C, c, hc, H⟩ := Resolvent.Solves.proof 0
  refine ⟨2 * |C| + 1, by linarith [abs_nonneg C], fun σ Q w hσ hw hQ => ?_⟩
  have hs : 0 < √σ := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hs2 : 1 / 2 ≤ √σ := Real.le_sqrt_of_sq_le (by linarith [hσ.1])
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  have h := fun z : Plane => H 0 (√σ) 0 le_rfl hs (by simp) measurable_zero (by simp) w z Q
    hw.aestronglyMeasurable (.of_forall fun x => (hQ x).trans
      (le_mul_of_one_le_right hQ0 (Real.one_le_exp (by positivity))))
  refine ⟨(h 0).2.1, fun x => ?_⟩
  have h1 := (h x).2.2.1 x
  simp only [sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h1
  have h2 : C * Q ≤ |C| * Q := by gcongr; exact le_abs_self C
  have h3 : 0 ≤ |C| * Q := by positivity
  refine ⟨h1.1.trans (by linarith), h1.2.trans ?_⟩
  have h4 : C / √σ ≤ 2 * |C| := by
    rw [div_le_iff₀ hs]
    nlinarith [le_abs_self C, abs_nonneg C]
  have h5 := mul_le_mul_of_nonneg_right h4 hQ0
  linarith

/-- The function `𝖯_θ N` for a function `N` of quadratic growth. -/
theorem mean_smooth {a K Q : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (b : Drift) {N : Plane → ℝ}
    (hN : Continuous N) (hQ : ∀ x, |N x| ≤ Q * (1 + ‖x‖) ^ 2) :
    ContDiff ℝ 1 (resolventMean a b K N) ∧
      IsWeakDriftSol univ a b (K ^ 2)⁻¹ (fun x => (K ^ 2)⁻¹ * N x) (resolventMean a b K N)
        (∇ (resolventMean a b K N)) := by
  obtain ⟨C, c, hc, H⟩ := Resolvent.Solves.proof (a * K)
  have hQ0 : 0 ≤ Q := by simpa using (abs_nonneg _).trans (hQ 0)
  set s := c / K with hs
  have hs0 : 0 < s := by positivity
  have h := H a K b ha hK le_rfl b.measurable_coe b.norm_value_le N 0
    (Q * (2 * (s⁻¹) ^ 2 * Real.exp s)) hN.aestronglyMeasurable (.of_forall fun x => ?_)
  · exact ⟨h.2.1, h.2.2.2⟩
  · refine (hQ x).trans ?_
    rw [mul_assoc Q]
    refine mul_le_mul_of_nonneg_left ?_ hQ0
    have h1 := Real.pow_div_factorial_le_exp (s * (1 + ‖x‖)) (by positivity) 2
    have h2 : (1 + ‖x‖) ^ 2 = 2 * s⁻¹ ^ 2 * ((s * (1 + ‖x‖)) ^ 2 / (Nat.factorial 2 : ℕ)) := by
      rw [show (Nat.factorial 2 : ℕ) = 2 from rfl]; push_cast; field_simp
    rw [h2, mul_assoc _ (Real.exp s), ← Real.exp_add, sub_zero]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (by positivity)
    congr 1
    rw [hs]; ring

/-- The local difference depends on the function in the square only. -/
theorem localDifference_congr {ω : Plane → ℝ} {l a σ : ℝ} (hσ : 0 < σ) {b : Plane → Plane}
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {h h' : Plane → ℝ}
    (e : h =ᵐ[volume.restrict (openSquare 0 l)] h') (x : Plane) :
    localDifference ω l a σ b h x = localDifference ω l a σ b h' x := by
  have hU := LocalSpace.isOpen_square 0 l
  have e1 : ⨍ y in openSquare 0 l, h y = ⨍ y in openSquare 0 l, h' y := average_congr e
  have e2 : ∀ (η r : ℝ) (m : ℝ), 0 < r →
      killedMean (openSquare 0 l) η b r (fun y => h y - m) x =
        killedMean (openSquare 0 l) η b r (fun y => h' y - m) x := fun η r m hr => by
    have h0 : killedLaw (openSquare 0 l) η b r x (openSquare 0 l)ᶜ = 0 := by
      rw [killedLaw, Measure.smul_apply, KilledB.killedGreen_compl Killed.Solves.proof hU
        (.inl (by positivity)) hb hb1 x, smul_zero]
    have hac : killedLaw (openSquare 0 l) η b r x ≪ volume :=
      (withDensity_absolutelyContinuous _ _).smul_left _
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 h0, hac.ae_le ((ae_restrict_iff' hU.measurableSet).1 e)]
      with y hy h1
    simp only [h1 hy]
  simp only [localDifference, e1]
  rw [e2 a 1 _ one_pos, e2 0 (√σ) _ (Real.sqrt_pos.2 hσ)]

end PlanarDrift.FlowClose
