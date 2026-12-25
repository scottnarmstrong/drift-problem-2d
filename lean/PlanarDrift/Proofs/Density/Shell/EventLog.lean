module

public import PlanarDrift.Proofs.Density.Shell.Close
public import PlanarDrift.Proofs.Density.Shell.Lengths

/-! The second part of assertion (iii) of the event in the proof of Proposition 9.7, §9.3:
`|log ∫ ρ_S ψ_h(· - a)| ≤ C log g⁻¹`, if the square `□_S(0)` and the squares of side `16 h` with
centres in a net are good. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

lemma inv_integral_profile_pos (hR : Density.Ring.Stmt) : 0 < (∫ x, ringProfile x)⁻¹ := by
  obtain ⟨-, -, -, h4, -⟩ := hR.1 1 one_pos
  have h0 : 0 ≤ ∫ x, ringProfile x := integral_nonneg fun x =>
    mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  refine inv_pos.2 (h0.lt_of_ne' fun h => ?_)
  unfold ringDensity at h4
  rw [h, inv_zero] at h4
  simp only [zero_mul, mul_zero, integral_zero] at h4
  exact zero_ne_one h4

lemma ringDensity_one_pos (hR : Density.Ring.Stmt) {y : Plane} (h7 : 11 / 16 ≤ ‖y‖)
    (h8 : ‖y‖ ≤ 13 / 16) : 0 < ringDensity 1 y := by
  have hI := inv_integral_profile_pos hR
  have h9 : 0 < ringProfile y := mul_pos (expNegInvGlue.pos_of_pos (by nlinarith))
    (expNegInvGlue.pos_of_pos (by nlinarith))
  unfold ringDensity
  rw [inv_one, one_smul]
  exact mul_pos (by norm_num) (mul_pos hI h9)

lemma exists_norm_three_quarters : ∃ p : Plane, ‖p‖ = 3 / 4 :=
  exists_norm_eq Plane (by norm_num)

/-- `ψ_1` is bounded from below in a disk. -/
lemma exists_ring_lower (hR : Density.Ring.Stmt) : ∃ (p : Plane) (c : ℝ), ‖p‖ = 3 / 4 ∧ 0 < c ∧
    ∀ y, ‖y - p‖ ≤ 1 / 16 → c ≤ ringDensity 1 y := by
  obtain ⟨p, hpn⟩ := exists_norm_three_quarters
  have hc : Continuous (ringDensity 1) := (hR.1 1 one_pos).1.continuous
  have hpos : ∀ y ∈ closedBall p (1 / 16), 0 < ringDensity 1 y := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    have h5 := norm_sub_norm_le y p
    have h6 := norm_sub_norm_le p y
    rw [norm_sub_rev] at h6
    exact ringDensity_one_pos hR (by linarith) (by linarith)
  obtain ⟨c, hc0, hcl⟩ := (isCompact_closedBall p (1 / 16)).exists_forall_le' hc.continuousOn hpos
  exact ⟨p, c, hpn, hc0, fun y hy => hcl y (by rwa [mem_closedBall, dist_eq_norm])⟩

lemma integrable_mul_ring (hR : Density.Ring.Stmt) {ρ : Plane → ℝ} (hρ : Continuous ρ) {s : ℝ}
    (hs : 0 < s) (a : Plane) : Integrable fun x => ρ x * ringDensity s (x - a) := by
  obtain ⟨h1, -, h3, -⟩ := hR.1 s hs
  refine (hρ.mul (h1.continuous.comp (continuous_id.sub continuous_const)))
    |>.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall a s) fun x hx => ?_
  by_contra h
  have h4 := (h3 _ (right_ne_zero_of_mul h)).2
  exact hx (by rw [mem_closedBall, dist_eq_norm]; exact h4.le)

/-- Upper and lower bounds for `∫ ρ_S ψ_h(· - a)`. -/
theorem exists_average_bounds (hR : Density.Ring.Stmt) (hD : Good.Densities.Stmt)
    (hA : Density.SmallAverage.Stmt) (hG : Gauge.Density.Stmt) :
    ∃ δ₀ c C : ℝ, δ₀ ∈ Ioc (0 : ℝ) 1 ∧ 0 < c ∧ 0 < C ∧ ∀ (η σ σ' h S : ℝ) (b : Drift)
      (a a₀ : Plane), 16 * h ≤ S → ‖a‖ + h ≤ S / 128 → dist a a₀ < h →
      IsGoodSquare η σ S δ₀ b 0 S → IsGoodSquare η σ' h δ₀ b a₀ (16 * h) →
        c * ((S / h) ^ 2)⁻¹ ≤ ∫ x, ringDensity h (x - a) * density η b S x ∧
          ∫ x, ringDensity h (x - a) * density η b S x ≤ C * (S / h) ^ 2 := by
  obtain ⟨p, c₁, hp, hc₁, hlow⟩ := exists_ring_lower hR
  obtain ⟨C₀, hC₀⟩ := hR.2 0
  obtain ⟨δ₁, c₂, C₂, hδ₁, hc₂, -, hD⟩ := hD
  obtain ⟨-, δ₂, hδ₂, hA⟩ := hA
  refine ⟨min δ₁ δ₂, 128 * c₂, (|C₀| + 1) * c₁⁻¹,
    ⟨lt_min hδ₁ hδ₂.1, (min_le_right _ _).trans hδ₂.2⟩,
    by positivity, by positivity, ?_⟩
  intro η σ σ' h S b a a₀ hhS haS ha g₁ g₂
  have hη := g₁.eta_pos
  have hS0 := g₁.length_pos
  have hh := g₂.length_pos
  have dens : ∀ r, 0 < r → Continuous (density η b r) ∧ ∀ x, 0 < density η b r x := fun r hr => by
    obtain ⟨C, hC, h⟩ := hG (η * r)
    obtain ⟨h1, h2, -⟩ := h η r b hη.le hr le_rfl b.measurable_coe b.norm_value_le
    exact ⟨h1, fun x => (by positivity : (0 : ℝ) < C⁻¹).trans_le (h2 x).1⟩
  obtain ⟨cS, pS⟩ := dens S hS0
  obtain ⟨ch, ph⟩ := dens h hh
  have mono : ∀ {x : Plane} {T δ : ℝ} {ℓ τ : ℝ}, δ ≤ δ₂ → IsGoodSquare η τ ℓ δ b x T →
      IsGoodSquare η τ ℓ δ₂ b x T := fun {x T δ ℓ τ} hδ hg =>
    ⟨hg.eta_pos, hg.length_pos, hg.length_le, hg.sigma_mem, hδ₂,
      ⟨hg.good.residual.trans (ENNReal.ofReal_le_ofReal hδ), fun z hz =>
        (hg.good.excess z hz).trans (ENNReal.ofReal_le_ofReal hδ)⟩⟩
  obtain ⟨-, hψ0, hψs, -, -, hψscale, -⟩ := hR.1 h hh
  constructor
  · have hsub : ball a h ⊆ openSquare a₀ (1 / 4 * (16 * h)) :=
      (ball_subset_ball' (by linarith)).trans (ball_subset_square (s := 2 * h) (by linarith))
    have hsub' : ball a h ⊆ openSquare a₀ (16 * h) :=
      (ball_subset_ball' (by linarith)).trans (ball_subset_square (s := 2 * h) (by linarith))
    have h1 := (hA η σ' h b a₀ a (16 * h) h (mono (min_le_right _ _) g₂) (by linarith) hsub').1
    have h2 : c₂ * (16 * h / S) ^ 2 * ∫ x, density η b h x * ringDensity h (x - a) ≤
        ∫ x, ringDensity h (x - a) * density η b S x := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_mul_ring hR ch hh a).const_mul _)
        ((integrable_mul_ring hR cS hh a).congr (.of_forall fun x => mul_comm _ _)) fun x => ?_
      by_cases hx : ringDensity h (x - a) = 0
      · simp [hx]
      · have h3 : x ∈ ball a h := by rw [mem_ball, dist_eq_norm]; exact (hψs _ hx).2
        have h4 := (hD η σ' h _ b a₀ (16 * h) S g₂ (min_le_left _ _) hhS x (hsub h3)).1
        rw [le_div_iff₀ (ph x)] at h4
        calc _ = ringDensity h (x - a) * (c₂ * (16 * h / S) ^ 2 * density η b h x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hψ0 _)
    have h3 : 128 * c₂ * ((S / h) ^ 2)⁻¹ = c₂ * (16 * h / S) ^ 2 * (1 / 2) := by
      field_simp; norm_num
    rw [h3]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  · set s := S / 8 with hs
    have hs0 : 0 < s := by positivity
    set a' : Plane := -(s • p) with ha'
    have ha'n : ‖a'‖ = 3 / 4 * s := by
      rw [ha', norm_neg, norm_smul, hp, Real.norm_of_nonneg hs0.le]; ring
    have hsub : ball a' s ⊆ openSquare 0 S := by
      refine (ball_subset_ball' (ε₂ := 2 * s) ?_).trans (ball_subset_square (by linarith))
      rw [dist_zero_right, ha'n]; linarith
    have h1 := (hA η σ S b 0 a' S s (mono (min_le_right _ _) g₁) le_rfl hsub).2
    obtain ⟨-, hs1, -, -, -, hs2, -⟩ := hR.1 s hs0
    have h2 : ∀ x, ringDensity h (x - a) ≤
        (|C₀| + 1) * (h ^ 2)⁻¹ * (c₁⁻¹ * s ^ 2) * ringDensity s (x - a') := fun x => by
      by_cases hx : ringDensity h (x - a) = 0
      · rw [hx]
        have := hs1 (x - a')
        positivity
      · have h3 := (hψs _ hx).2
        have h4 : ‖x‖ ≤ s / 16 := by
          have := norm_le_norm_add_norm_sub' x a
          linarith
        have h5 : c₁ ≤ ringDensity 1 (s⁻¹ • (x - a')) := hlow _ (by
          have e : s⁻¹ • (x - a') - p = s⁻¹ • x := by
            rw [ha', sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul,
              add_sub_cancel_right]
          rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0]
          linarith)
        have h6 := (hC₀ h hh (x - a)).1
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hψ0 _), add_zero] at h6
        have h7 : 1 ≤ c₁⁻¹ * s ^ 2 * ringDensity s (x - a') := by
          rw [hs2]
          calc (1 : ℝ) = c₁⁻¹ * c₁ := (inv_mul_cancel₀ hc₁.ne').symm
            _ ≤ c₁⁻¹ * ringDensity 1 (s⁻¹ • (x - a')) := by gcongr
            _ = _ := by field_simp
        calc _ ≤ C₀ * (h ^ 2)⁻¹ := h6
          _ ≤ (|C₀| + 1) * (h ^ 2)⁻¹ * 1 := by
              rw [mul_one]; gcongr; linarith [le_abs_self C₀]
          _ ≤ (|C₀| + 1) * (h ^ 2)⁻¹ * (c₁⁻¹ * s ^ 2 * ringDensity s (x - a')) := by gcongr
          _ = _ := by ring
    calc _ ≤ ∫ x, (|C₀| + 1) * (h ^ 2)⁻¹ * (c₁⁻¹ * s ^ 2) *
          (density η b S x * ringDensity s (x - a')) := by
          refine integral_mono ((integrable_mul_ring hR cS hh a).congr
            (.of_forall fun x => mul_comm _ _)) ((integrable_mul_ring hR cS hs0 a').const_mul _)
            fun x => ?_
          calc _ ≤ _ := mul_le_mul_of_nonneg_right (h2 x) (pS x).le
            _ = _ := by ring
      _ ≤ (|C₀| + 1) * (h ^ 2)⁻¹ * (c₁⁻¹ * s ^ 2) * 2 := by
          rw [integral_const_mul]; gcongr
      _ ≤ _ := by
          have : 0 < (|C₀| + 1) * (h ^ 2)⁻¹ * c₁⁻¹ * S ^ 2 := by positivity
          calc _ = 1 / 32 * ((|C₀| + 1) * (h ^ 2)⁻¹ * c₁⁻¹ * S ^ 2) := by rw [hs]; ring
            _ ≤ (|C₀| + 1) * (h ^ 2)⁻¹ * c₁⁻¹ * S ^ 2 := by linarith
            _ = _ := by field_simp

/-- `|f(a)| ≤ 41 log g⁻¹`. -/
theorem exists_log_le (hR : Density.Ring.Stmt) (hD : Good.Densities.Stmt)
    (hA : Density.SmallAverage.Stmt) (hG : Gauge.Density.Stmt) :
    ∃ δ₀ L : ℝ, δ₀ ∈ Ioc (0 : ℝ) 1 ∧ ∀ (η Q σ σ' : ℝ), Comparable η Q → ∀ (j : ℕ) (b : Drift)
      (a a₀ : Plane), L ≤ Real.log (shellCoupling η Q j)⁻¹ →
        ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) → dist a a₀ < shellTile η Q j →
        IsGoodSquare η σ (shellLength η Q j) δ₀ b 0 (shellLength η Q j) →
        IsGoodSquare η σ' (shellTile η Q j) δ₀ b a₀ (16 * shellTile η Q j) →
          |shellLog η b Q j a| ≤ 41 * Real.log (shellCoupling η Q j)⁻¹ := by
  obtain ⟨δ₀, c, C, hδ₀, hc, hC, h⟩ := exists_average_bounds hR hD hA hG
  refine ⟨δ₀, max (Real.log C) (-Real.log c), hδ₀, fun η Q σ σ' H j b a a₀ hL ha haa g₁ g₂ => ?_⟩
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  obtain ⟨-, t1, t2⟩ := H.tile j
  obtain ⟨o1, o2⟩ := H.outer j
  have hh := g₂.length_pos
  have hS := g₁.length_pos
  have hhr : 1000 * shellTile η Q j ≤ shellRadius η Q j := by
    have : shellCoupling η Q j ^ 4 ≤ 1 / 1000 := by
      calc _ ≤ shellCoupling η Q j ^ 1 := pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
        _ ≤ _ := by linarith
    nlinarith
  have hd : 1000 * shellRadius η Q (j + 1) ≤ shellLength η Q j := by
    refine le_trans ?_ o1
    rw [shellOuter, rpow_neg_two hg]
    gcongr
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  obtain ⟨b1, b2⟩ := h η σ σ' _ _ b a a₀ (by linarith) (by linarith) haa g₁ g₂
  set u := shellLength η Q j / shellTile η Q j with hu
  have hu1 : 1 ≤ u := (one_le_div hh).2 (by linarith)
  have hug : u ≤ (shellCoupling η Q j ^ 20)⁻¹ := by
    rw [hu, div_le_iff₀ hh]
    have h1 := (H.radius_succ j).2.le
    calc _ ≤ (shellCoupling η Q j ^ 5)⁻¹ * (2 * (shellCoupling η Q j ^ 10)⁻¹ *
          (2 * (shellCoupling η Q j ^ 4)⁻¹ * shellTile η Q j)) := by
          refine o2.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
          gcongr
          rw [mul_assoc, ← div_eq_inv_mul, ← div_le_iff₀' (by norm_num),
            le_div_iff₀ (by positivity)]
          linarith
      _ = 4 * shellCoupling η Q j * ((shellCoupling η Q j ^ 20)⁻¹ * shellTile η Q j) := by
          field_simp; norm_num
      _ ≤ 1 * ((shellCoupling η Q j ^ 20)⁻¹ * shellTile η Q j) := by gcongr; linarith
      _ = _ := one_mul _
  have hlu : 2 * Real.log u ≤ 40 * Real.log (shellCoupling η Q j)⁻¹ := by
    have h1 := Real.log_le_log (by linarith) hug
    rw [← inv_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlu0 := Real.log_nonneg hu1
  have hpos : 0 < c * (u ^ 2)⁻¹ := by positivity
  have h1 := Real.log_le_log hpos b1
  have h2 := Real.log_le_log (hpos.trans_le b1) b2
  rw [Real.log_mul hc.ne' (by positivity), Real.log_inv, Real.log_pow] at h1
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow] at h2
  push_cast at h1 h2
  have h3 := (le_max_left _ _).trans hL
  have h4 := (le_max_right _ _).trans hL
  unfold shellLog
  exact abs_le.2 ⟨by linarith, by linarith⟩

end DensShell

end PlanarDrift
