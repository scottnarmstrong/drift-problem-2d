module

public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Residual.LeadingA.Cells
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Statements.Sharp.Iterated

/-! The independence of the sums `S_r'` for distant lengths, §13.2: proof of `Sharp.FarScales`. If
`φ` vanishes in `B_c` and `r` is large, then `S_r'` is determined by the drift in the annulus
`cr/2 < |x| < 2ρr`. For the powers of a large power of two these annuli have mutual distances at
least one, and (P2) applies. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace

namespace PlanarDrift

namespace FarScales

/-- The annulus `cr/2 < |x| < 2ρr`. -/
@[expose] def farAnnulus (c ρ r : ℝ) : Set Plane := {x | c * r / 2 < ‖x‖ ∧ ‖x‖ < 2 * ρ * r}

lemma isOpen_farAnnulus (c ρ r : ℝ) : IsOpen (farAnnulus c ρ r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annuli of two lengths with a large quotient have a distance of at least one. -/
lemma one_le_dist {c ρ r r' : ℝ} (hc : 0 < c) (hr : 1 ≤ r) (h : (4 * ρ + 2) / c * r ≤ r')
    {x y : Plane} (hx : x ∈ farAnnulus c ρ r) (hy : y ∈ farAnnulus c ρ r') : 1 ≤ dist x y := by
  have h1 : (4 * ρ + 2) * r ≤ c * r' := by
    have := mul_le_mul_of_nonneg_left h hc.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
  have h2 := norm_sub_norm_le y x
  rw [dist_comm, dist_eq_norm]
  linarith [hx.2, hy.1]

lemma norm_le_of_mem {x a : Plane} {l : ℝ} (h : x ∈ openSquare a l) : ‖x - a‖ ≤ l := by
  have h0 := h 0
  have h1 := h 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (x 0 - a 0)]
  refine abs_le_of_sq_le_sq' ?_ hl |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  have h2 := sq_lt_sq' (by linarith [abs_nonneg (x 0 - a 0)] : -(l / 2) < |x 0 - a 0|) h0
  have h3 := sq_lt_sq' (by linarith [abs_nonneg (x 1 - a 1)] : -(l / 2) < |x 1 - a 1|) h1
  rw [sq_abs] at h2 h3
  linarith [sq_nonneg l]

variable {S : Scales}

/-- The halos which matter lie in the annulus. -/
lemma haloAt_subset {c ρ : ℝ} (hr : 0 < S.r) (hN : S.N * S.h < c / 2) {z : Fin 2 → ℤ}
    (h1 : c ≤ ‖S.h • latticePoint z‖) (h2 : ‖S.h • latticePoint z‖ < ρ) :
    S.haloAt z ⊆ farAnnulus c ρ S.r := by
  intro y hy
  have h3 := norm_le_of_mem hy
  have e : S.r₀ = S.r * S.h := by rw [Scales.h]; field_simp
  have h4 : ‖S.r₀ • latticePoint z‖ = S.r * ‖S.h • latticePoint z‖ := by
    rw [e, mul_smul, norm_smul, Real.norm_of_nonneg hr.le]
  have h5 : S.N * S.r₀ < S.r * (c / 2) := by
    rw [e]
    calc _ = S.r * (S.N * S.h) := by ring
      _ < _ := mul_lt_mul_of_pos_left hN hr
  have h6 := mul_le_mul_of_nonneg_left h1 hr.le
  have h7 := mul_lt_mul_of_pos_left h2 hr
  have h8 := abs_le.1 (abs_norm_sub_norm_le y (S.r₀ • latticePoint z))
  have h9 : S.r * (c / 2) ≤ S.r * ρ := by
    have := norm_nonneg (S.h • latticePoint z)
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  exact ⟨by linarith [h8.1], by linarith [h8.2]⟩

/-- `S_r'` is determined by the drift in the annulus. -/
lemma measurable_mainSum {ω φ : Plane → ℝ} {c ρ : ℝ} (hr : 0 < S.r) (hN : S.N * S.h < c / 2)
    (hs : ∀ z, Measurable[Drift.sigma (S.haloAt z)]
      (S.localCell ω (EuclideanSpace.single 0 1) z))
    (hφ : tsupport φ ⊆ Metric.ball 0 ρ) (h0 : ∀ x ∈ Metric.ball (0 : Plane) c, φ x = 0)
    (ρ' : ℝ) : Measurable[Drift.sigma (farAnnulus c ρ S.r)] (S.mainSum ω φ ρ') := by
  unfold Scales.mainSum Scales.blockPart
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun z _ => ?_) _
  by_cases hz : φ (S.h • latticePoint z) = 0
  · simp only [hz, zero_mul]
    exact measurable_const
  have h1 : c ≤ ‖S.h • latticePoint z‖ := by
    by_contra h
    exact hz (h0 _ (by simpa using h))
  have h2 : ‖S.h • latticePoint z‖ < ρ := by simpa using hφ (subset_tsupport _ hz)
  unfold Scales.centeredCell
  refine Measurable.const_mul (Measurable.sub_const ?_ _) _
  exact (hs z).mono (Drift.sigma_mono (Norms.isOpen_openSquare _ _).measurableSet
    (isOpen_farAnnulus _ _ _).measurableSet (haloAt_subset hr hN h1 h2)) le_rfl

end FarScales

open SharpFrame FarScales in
/-- The sums `S_r'` for the powers of a large power of two are independent, §13.2. -/
theorem Sharp.FarScales.proof_of (hN : Sharp.Numbers.Stmt) (hF : Residual.LocalField.Stmt) :
    Sharp.FarScales.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C₀, -, hN⟩ := hN μ Q hμ
  obtain ⟨C, -, hF⟩ := hF
  obtain ⟨B, -, hB⟩ := LeadingLocal.exists_isCkTest_cell hω
  refine ⟨100, fun A hA => ?_⟩
  have hP : AtAllLengths μ Q A fun S => 1 ≤ (S 1).P :=
    ⟨1, fun _ _ _ hP => ⟨1, one_pos, fun _ _ _ => hP⟩⟩
  refine atAll_mono (atAll_and (hN A hA) hP) ?_
  rintro Cst P η - hη - ⟨hN, hP⟩ φ ρ c hφ hρ hc h0
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  replace hP : 1 ≤ P := hP
  -- for large lengths `S_r'` is determined by the drift in the annulus
  have hm : ∀ᶠ n : ℕ in atTop,
      Measurable[Drift.sigma (farAnnulus c ρ (2 ^ n))] ((S (2 ^ n)).mainSum ω φ ρ) := by
    filter_upwards [hN 1 (4 / c) (1 / 10) one_pos (by norm_num)] with n hn
    obtain ⟨hR, -, h2, -⟩ := hn
    have hr0 : 0 < (S (2 ^ n)).r₀ := by
      have := hR.le_r₀
      linarith [inv_one (G := ℝ)]
    have hN4 : 4 ≤ (S (2 ^ n)).N := by
      have h3 := hR.le_log
      rw [inv_one] at h3
      have h4 : (1 : ℝ) ≤ P * Real.log (S (2 ^ n)).g⁻¹ := one_le_mul_of_one_le_of_one_le hP h3
      have h5 : A * P * Real.log (S (2 ^ n)).g⁻¹ ≤ (S (2 ^ n)).N := hR.le_N
      have h6 : (4 : ℝ) ≤ (S (2 ^ n)).N := by
        refine le_trans ?_ h5
        rw [mul_assoc]
        nlinarith
      exact_mod_cast h6
    have hNh : (S (2 ^ n)).N * (S (2 ^ n)).h < c / 2 := by
      have hg := hR.g_pos
      have h3 : 4 / c * (S (2 ^ n)).N * (S (2 ^ n)).h ≤ 1 := by
        have h4 : (0 : ℝ) ≤ (S (2 ^ n)).h := (by positivity : (0 : ℝ) ≤ _).trans hR.le_h
        refine (mul_le_mul h2 hR.h_le h4 (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hg]
        norm_num
      rw [mul_assoc, div_mul_eq_mul_div, div_le_one hc] at h3
      linarith
    refine measurable_mainSum (S := S (2 ^ n)) (by positivity : (0 : ℝ) < 2 ^ n) hNh
      (fun z => ?_) hρ h0 ρ
    exact ((hF (S (2 ^ n)) z hη hr0 hN4 hR.δ_pos.le hR.σ_mem).2.2 _ B
      (hB _ (by simp) z)).1
  obtain ⟨j, hj⟩ := eventually_atTop.1 hm
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((4 * ρ + 2) / c) (one_lt_two (α := ℝ))
  have hle : ∀ k, j ≤ (m + 1) * (j + k) := fun k => by nlinarith [Nat.zero_le (m * (j + k))]
  have hX := fun k => hj _ (hle k)
  refine ⟨m + 1, j, by lia, fun k => (hX k).mono
    (Drift.sigma_le (isOpen_farAnnulus _ _ _).measurableSet) le_rfl, ?_⟩
  have hlt : ∀ k k' : ℕ, k < k' → ∀ x ∈ farAnnulus c ρ (2 ^ ((m + 1) * (j + k))),
      ∀ y ∈ farAnnulus c ρ (2 ^ ((m + 1) * (j + k'))), 1 ≤ dist x y := by
    intro k k' hk x hx y hy
    refine one_le_dist hc (one_le_pow₀ one_le_two) ?_ hx hy
    calc _ ≤ (2 : ℝ) ^ m * 2 ^ ((m + 1) * (j + k)) := by gcongr
      _ = 2 ^ (m + (m + 1) * (j + k)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by nlinarith)
  refine (Bg.SeparatedIndep.proof Drift ℕ μ (fun U => Drift.sigma U)
    (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
    (fun U U' hU => hμ.independent U U' U.isOpen U'.isOpen hU)
    (fun k => ⟨farAnnulus c ρ (2 ^ ((m + 1) * (j + k))), isOpen_farAnnulus _ _ _⟩) ?_).2
    (fun _ => ℝ) _ hX
  intro k k' hne x hx y hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt k k' h x hx y hy
  · rw [dist_comm]
    exact hlt k' k h y hy x hx

end PlanarDrift
