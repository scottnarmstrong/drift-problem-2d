module

public import PlanarDrift.Proofs.Bg.Harmonic.Connected
public import PlanarDrift.Proofs.Good.AssemblyRatios
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Good.RatiosB.Averages
public import PlanarDrift.Proofs.Good.RatiosB.Fourier
public import PlanarDrift.Proofs.Good.RatiosB.Mollify
public import PlanarDrift.Proofs.Good.RatiosB.Quotient
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Proofs.Closing.Elliptic2

/-! Section 8, `Good.Ring`: Step 1 of the proof of Proposition 8.13, (8.10), §8.5. No
compactness argument: the quotient `f = w/ρ`, in units of `s` and divided by `∫ f ψ`, is within
`C(N)δ` of a smooth function `H ≥ 0` with `|ΔH| ≤ C(N)δ` (`exists_almost_harmonic_quotient`), its
two averages are given by `Good.AveragesGauged`, and `fourierCircle_of_five_le` applies to `H` for
`N' = N - 1/2`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace RatiosB

/-- The normalized quotient is close to an almost harmonic function `H` whose two averages are
almost one. -/
theorem exists_almost_harmonic_quotient (hS : Good.HarnackGauged.Stmt)
    (hP : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt) (hT : TK.Harmonic.Stmt)
    (hR : Good.RingDensity.Stmt) {N t CA : ℝ} (hN : 0 < N) (ht : 0 < t) (htN : 3 * t ≤ 4 * N)
    (hCA : 0 < CA) {D K V : Set Plane} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDN : D ⊆ Metric.ball 0 N) (hK : IsCompact K) (hKD : K ⊆ D)
    (hVK : ∀ x ∈ V, openSquare x (3 * t) ⊆ K) (hV₁ : annulus 0 (1 / 2) 1 ⊆ V)
    (hV₂ : annulus 0 (2 / 2) 2 ⊆ V) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (s : ℝ), 0 < s →
      IsGaugedSquare η b ρ k e σ r δ a (4 * N * s) → δ ≤ δ₀ →
      ∀ w ∈ posSols η b ((fun x => a + s • x) '' D),
        |Real.log ((∫ x, w x / ρ x * ringDensity (2 * s) (x - a)) /
          ∫ x, w x / ρ x * ringDensity s (x - a))| ≤ CA * δ →
        ∃ (c : ℝ) (H : Plane → ℝ), 0 < c ∧ ContDiff ℝ 2 H ∧ (∀ x, 0 ≤ H x) ∧
          |(∫ x, H x * ringDensity 1 x) - 1| ≤ C * δ ∧
          |(∫ x, H x * (ringDensity 1 ((2 : ℝ)⁻¹ • x) / 4)) - 1| ≤ C * δ ∧
          ∀ x ∈ V, |H x - w (a + s • x) / (c * ρ (a + s • x))| ≤ C * δ ∧ |Δ H x| ≤ C * δ := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := exists_unit_approx hS hP hA hT hN ht htN hD hDc hDN hK hKD
  obtain ⟨C₂, hC₂, h2⟩ := exists_almost_harmonic (half_pos ht)
  obtain ⟨ψt, ψ0, -, ψi, -⟩ := hR 1 one_pos
  obtain ⟨χt, χ0, -, χi, χe⟩ := hR 2 two_pos
  have hself : ∀ x ∈ V, x ∈ K := fun x hx => hVK x hx fun i => by simp; positivity
  set B := C₂ * (C₁ * C₁) with hB
  have hB0 : 0 ≤ B := mul_nonneg hC₂ (mul_pos hC₁ hC₁).le
  refine ⟨min δ₁ CA⁻¹, B + 2 * CA, lt_min hδ₁ (inv_pos.2 hCA),
    add_pos_of_nonneg_of_pos hB0 (mul_pos two_pos hCA),
    fun η b ρ k e σ r δ a s hs hg hδ w hw hlog => ?_⟩
  have hδ0 := hg.delta_pos
  obtain ⟨hfc, hf0, hfH, hfg⟩ := h1 η b ρ k e σ r δ a s hs hg (hδ.trans (min_le_left _ _)) w hw
    (fun x => w (a + s • x) / ρ (a + s • x)) fun x => rfl
  set f : Plane → ℝ := fun x => w (a + s • x) / ρ (a + s • x) with hf
  have hA₁ : IsOpen (annulus 0 (1 / 2) 1) := isOpen_annulus _ _ _
  have hA₂ : IsOpen (annulus 0 (2 / 2) 2) := isOpen_annulus _ _ _
  have hK₁ : annulus 0 (1 / 2) 1 ⊆ K := fun x hx => hself x (hV₁ hx)
  have hK₂ : annulus 0 (2 / 2) 2 ⊆ K := fun x hx => hself x (hV₂ hx)
  have hfc₁ := hfc.mono (hK₁.trans hKD)
  have hfc₂ := hfc.mono (hK₂.trans hKD)
  have lower₁ : ∀ x ∈ K, f x / C₁ ≤ ∫ y, f y * ringDensity 1 y := fun x hx =>
    le_average hA₁ ψt ψ0 ψi hfc₁ fun y hy => by
      rw [div_le_iff₀ hC₁, mul_comm]
      exact hfH x hx y (hK₁ hy)
  have lower₂ : ∀ x ∈ K, f x / C₁ ≤ ∫ y, f y * ringDensity 2 y := fun x hx =>
    le_average hA₂ χt χ0 χi hfc₂ fun y hy => by
      rw [div_le_iff₀ hC₁, mul_comm]
      exact hfH x hx y (hK₂ hy)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ K := by
    refine ⟨EuclideanSpace.single 0 (3 / 4), hK₁ ⟨?_, ?_⟩⟩ <;>
    · rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
      norm_num
  set c := ∫ y, f y * ringDensity 1 y with hc
  set c₂ := ∫ y, f y * ringDensity 2 y with hc₂
  have hq0 : 0 < f x₀ / C₁ := div_pos (hf0 x₀ (hKD hx₀)) hC₁
  have hc0 : 0 < c := hq0.trans_le (lower₁ x₀ hx₀)
  have hc₂0 : 0 < c₂ := hq0.trans_le (lower₂ x₀ hx₀)
  -- the averages
  have hratio : |c₂ / c - 1| ≤ 2 * (CA * δ) := by
    refine abs_sub_one_le_of_log (div_pos hc₂0 hc0) ?_ ?_
    · calc CA * δ ≤ CA * CA⁻¹ :=
          mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hCA.le
        _ = 1 := mul_inv_cancel₀ hCA.ne'
    · have e1 := integral_ringDensity hs 1 a fun x => w x / ρ x
      have e2 := integral_ringDensity hs 2 a fun x => w x / ρ x
      rw [one_mul] at e1
      rwa [e1, e2] at hlog
  -- the almost harmonic function
  have hfK : ∀ x ∈ K, 0 ≤ f x ∧ f x ≤ C₁ * c := fun x hx =>
    ⟨(hf0 x (hKD hx)).le, ((div_le_iff₀ hC₁).1 (lower₁ x hx)).trans_eq (mul_comm _ _)⟩
  obtain ⟨h, hh, hh0, hhV⟩ := h2 V K f (C₁ * δ * (C₁ * c)) (C₁ * c) hK.measurableSet
    ((hfc.mono hKD).aestronglyMeasurable hK.measurableSet) hfK fun x hx => by
      obtain ⟨g, hg1, hg2, hg3⟩ := hfg (C₁ * c) (mul_pos hC₁ hc0).le (fun y hy => (hfK y hy).2) x
        (hVK x hx)
      refine ⟨openSquare x (2 * t), g, Spaces.isOpen_openSquare _ _, fun y hy i => ?_,
        (openSquare_mono x (by linarith only [ht])).trans (hVK x hx), hg1, hg2, hg3⟩
      have h3 : |y i - x i| ≤ dist y x := by
        rw [dist_eq_norm]; exact PiLp.norm_apply_le (y - x) i
      linarith only [h3, Metric.mem_ball.1 hy]
  have eB : c⁻¹ * (C₂ * (C₁ * δ * (C₁ * c))) = B * δ := by
    rw [hB, inv_mul_eq_iff_eq_mul₀ hc0.ne']; ring
  have hBδ : B * δ ≤ (B + 2 * CA) * δ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos two_pos hCA).le) hδ0.le
  have hHc : Continuous fun x => c⁻¹ * h x := continuous_const.mul hh.continuous
  have hdist : ∀ x ∈ V, |c⁻¹ * h x - c⁻¹ * f x| ≤ B * δ := fun x hx => by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc0), ← eB]
    exact mul_le_mul_of_nonneg_left (hhV x hx).1 (inv_pos.2 hc0).le
  have eint : ∀ ψ : Plane → ℝ, ∫ x, c⁻¹ * f x * ψ x = c⁻¹ * ∫ x, f x * ψ x := fun ψ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_assoc _ _ _)
  refine ⟨c, fun x => c⁻¹ * h x, hc0, contDiff_const.mul hh,
    fun x => mul_nonneg (inv_pos.2 hc0).le (hh0 x), ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h3 := abs_average_sub_le (v := fun x => c⁻¹ * f x) hA₁ ψt ψ0 ψi
      hHc.continuousOn (continuousOn_const.mul hfc₁)
      fun x hx => hdist x (hV₁ hx)
    rw [eint, ← hc, inv_mul_cancel₀ hc0.ne'] at h3
    exact h3.trans hBδ
  · have h3 := abs_average_sub_le (v := fun x => c⁻¹ * f x) hA₂ χt χ0 χi
      hHc.continuousOn (continuousOn_const.mul hfc₂)
      fun x hx => hdist x (hV₂ hx)
    rw [eint, ← hc₂] at h3
    have e4 : ∀ x, ringDensity 1 ((2 : ℝ)⁻¹ • x) / 4 = ringDensity 2 x := fun x => by
      rw [χe x]; ring
    simp only [e4]
    have h4 : c⁻¹ * c₂ = c₂ / c := by ring
    rw [h4] at h3
    refine (abs_sub_le _ _ _).trans ((add_le_add h3 hratio).trans_eq ?_)
    ring
  · have e5 : w (a + s • x) / (c * ρ (a + s • x)) = c⁻¹ * f x := by rw [hf]; ring
    rw [e5]
    exact (hdist x hx).trans hBδ
  · have e6 : Δ (fun x => c⁻¹ * h x) x = c⁻¹ * Δ h x :=
      InnerProductSpace.laplacian_smul c⁻¹ hh.contDiffAt
    rw [e6, abs_mul, abs_of_pos (inv_pos.2 hc0)]
    refine le_trans ?_ hBδ
    rw [← eB]
    exact mul_le_mul_of_nonneg_left (hhV x hx).2 (inv_pos.2 hc0).le

theorem image_annulus (a : Plane) {s : ℝ} (hs : 0 < s) (c d : ℝ) :
    (fun x => a + s • x) '' annulus 0 c d = annulus a (s * c) (s * d) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [annulus, mem_ofPred_eq, dist_zero_right] at hx
    simp only [annulus, mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hs, mul_lt_mul_of_pos_left hx.2 hs⟩
  · intro hy
    refine ⟨s⁻¹ • (y - a), ?_, by simp [smul_smul, hs.ne']⟩
    simp only [annulus, mem_ofPred_eq, dist_eq_norm] at hy
    simp only [annulus, mem_ofPred_eq, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le]
    exact ⟨(lt_inv_mul_iff₀ hs).2 hy.1, (inv_mul_lt_iff₀ hs).2 hy.2⟩

theorem image_ball (a : Plane) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    (fun x => a + s • x) '' Metric.ball 0 d = Metric.ball a (s * d) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left hx hs
  · intro hy
    refine ⟨s⁻¹ • (y - a), ?_, by simp [smul_smul, hs.ne']⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    exact (inv_mul_lt_iff₀ hs).2 hy

end RatiosB

open RatiosB

/-- `u.s8.ring`, Step 1, (8.10), §8.5. -/
theorem Good.Ring.proof_of (hS : Good.HarnackGauged.Stmt) (hR : Good.RingDensity.Stmt)
    (hV : Good.AveragesGauged.Stmt) (hD : Density.SolutionRules.Stmt) : Good.Ring.Stmt := by
  have hP := Good.GaugeProduct.proof
  have hA := Good.GaugeAdjoint.proof
  have hT := TK.Harmonic.proof
  intro N hN
  have hN0 : 0 < N := by linarith only [hN]
  obtain ⟨δA, CA, hδA, hCA, hV⟩ := hV N hN
  obtain ⟨ψt, ψ0, ψr, ψi, -⟩ := hR 1 one_pos
  set N' := N - 1 / 2 with hN'
  set N'' := N - 1 / 4 with hN''
  have hN'0 : 0 < N' := by linarith only [hN, hN']
  have hN''0 : 0 < N'' := by linarith only [hN, hN'']
  set t := (16 * N ^ 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : 3 * t < 1 / 4 := by
    have h64 : (8 : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) hN 2
    have : t ≤ 1 / 1024 := by
      rw [ht, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [h64])
    linarith only [this]
  have hinv : 1 / N'' + 3 * t < 1 / N' := by
    have h1 : 1 / N' - 1 / N'' = 1 / 4 / (N' * N'') := by
      rw [div_sub_div _ _ hN'0.ne' hN''0.ne']
      congr 1
      rw [hN', hN'']; ring
    have h2 : 1 / 4 / (N * N) ≤ 1 / 4 / (N' * N'') :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hN'0 hN''0)
        (mul_le_mul (by linarith only [hN']) (by linarith only [hN'']) hN''0.le hN0.le)
    have h3 : 1 / 4 / (N * N) = 4 * t := by rw [ht]; ring
    linarith only [h1, h2, h3, ht0]
  have hNN : 1 / N < 1 / N'' := one_div_lt_one_div_of_lt hN''0 (by linarith only [hN''])
  have hN'2 : 1 / N' < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith only [hN, hN'])
  obtain ⟨CF, hF⟩ := fourierCircle_of_five_le N' (ringDensity 1) (by linarith only [hN, hN'])
    (by simpa [annulus] using ψt) ψ0 ψr ψi
  -- the two sets of domains
  have near : ∀ x y : Plane, y ∈ openSquare x (3 * t) → ‖x‖ < ‖y‖ + 3 * t ∧ ‖y‖ < ‖x‖ + 3 * t := by
    intro x y hy
    have h1 := norm_lt_of_mem_openSquare hy
    have h2 := abs_le.1 (abs_norm_sub_norm_le y x)
    exact ⟨by linarith only [h1, h2.1], by linarith only [h1, h2.2]⟩
  set K₁ : Set Plane := {x | 1 / N'' ≤ ‖x‖ ∧ ‖x‖ ≤ N''} with hK₁
  have hK₁c : IsCompact K₁ := by
    refine (isCompact_closedBall (0 : Plane) N'').of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    simpa using hx.2
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := exists_almost_harmonic_quotient hS hP hA hT hR
    (D := annulus 0 (1 / N) N) (K := K₁) (V := {x | 1 / N' < ‖x‖ ∧ ‖x‖ < N'}) hN0 ht0
    (by linarith only [ht1, hN]) hCA (isOpen_annulus _ _ _)
    (isPreconnected_annulus (by positivity))
    (fun x hx => hx.2) hK₁c
    (fun x hx => ⟨by rw [dist_zero_right]; exact hNN.trans_le hx.1,
      by rw [dist_zero_right]; exact hx.2.trans_lt (by linarith only [hN''])⟩)
    (fun x hx y hy => ⟨by linarith only [(near x y hy).1, hx.1, hinv],
      by linarith only [(near x y hy).2, hx.2, ht1, hN', hN'']⟩)
    (fun x hx => by
      simp only [annulus, dist_zero_right, mem_ofPred_eq] at hx
      exact ⟨by linarith only [hx.1, hNN, hN'2], by linarith only [hx.2, hN', hN, hN'']⟩)
    (fun x hx => by
      simp only [annulus, dist_zero_right, mem_ofPred_eq] at hx
      exact ⟨by linarith only [hx.1, hNN, hN'2], by linarith only [hx.2, hN', hN, hN'']⟩)
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h2⟩ := exists_almost_harmonic_quotient hS hP hA hT hR
    (D := Metric.ball 0 N) (K := Metric.closedBall 0 N'') (V := Metric.ball 0 N') hN0 ht0
    (by linarith only [ht1, hN]) hCA Metric.isOpen_ball (convex_ball _ _).isPreconnected
    subset_rfl (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (by linarith only [hN'']))
    (fun x hx y hy => by
      rw [mem_ball_zero_iff] at hx
      rw [mem_closedBall_zero_iff]
      linarith only [(near x y hy).2, hx, ht1, hN', hN''])
    (fun x hx => Metric.mem_ball.2 (by linarith only [hx.2, hN', hN, hN'']))
    (fun x hx => Metric.mem_ball.2 (by linarith only [hx.2, hN', hN, hN'']))
  -- the numbers
  set γ := 5 / N - 4 / (N' - 1) with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos, div_lt_div_iff₀ (by linarith only [hN, hN']) hN0]
    linarith only [hN, hN']
  have fin : ∀ C δ x y : ℝ, 0 < C → 0 ≤ δ → δ ≤ γ / (C * (1 + |CF|)) → |x - y| ≤ C * δ →
      |x - 1| ≤ 4 / (N' - 1) + CF * (C * δ) → |y - 1| ≤ 5 / N := by
    intro C δ x y hC hδ0 hδ h3 h4
    have h5 : δ * (C * (1 + |CF|)) ≤ γ := (le_div_iff₀ (by positivity)).1 hδ
    have h6 : CF * (C * δ) ≤ |CF| * (C * δ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h7 := abs_sub_le y x 1
    rw [abs_sub_comm y x] at h7
    have h8 : γ + 4 / (N' - 1) = 5 / N := by rw [hγ]; ring
    linarith only [h3, h4, h5, h6, h7, h8]
  refine ⟨min δA (min (min δ₁ (γ / (C₁ * (1 + |CF|)))) (min δ₂ (γ / (C₂ * (1 + |CF|))))),
    lt_min hδA (lt_min (lt_min hδ₁ (div_pos hγ0 (by positivity)))
      (lt_min hδ₂ (div_pos hγ0 (by positivity)))), fun η b ρ k e σ r δ a s hs hg hδ => ?_⟩
  have hδ0 := hg.delta_pos
  obtain ⟨d1, d2⟩ := le_min_iff.1 hδ
  obtain ⟨d3, d4⟩ := le_min_iff.1 d2
  obtain ⟨d5, d6⟩ := le_min_iff.1 d3
  obtain ⟨d7, d8⟩ := le_min_iff.1 d4
  have hside : 4 * N * s ∈ Icc (2 * N * s) (4 * N * s) :=
    ⟨mul_le_mul_of_nonneg_right (by linarith only [hN0]) hs.le, le_rfl⟩
  have eA : (fun x => a + s • x) '' annulus 0 (1 / N) N = annulus a (s / N) (N * s) := by
    rw [image_annulus a hs, mul_one_div, mul_comm s N]
  have eB : (fun x => a + s • x) '' Metric.ball 0 N = Metric.ball a (N * s) := by
    rw [image_ball a hs, mul_comm]
  have unit : ∀ x : Plane, a + s • (s⁻¹ • (x - a)) = x := fun x => by simp [smul_smul, hs.ne']
  have nunit : ∀ x : Plane, ‖s⁻¹ • (x - a)‖ = s⁻¹ * dist x a := fun x => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, dist_eq_norm]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hav := (hV η b ρ k e σ r δ a _ s hg d1 hs hside w hw).2
    obtain ⟨c, H, hc, hH, hH0, i1, i2, hHV⟩ := h1 η b ρ k e σ r δ a s hs hg d5 w
      (by rw [eA]; exact ⟨hw.1.imp fun p hp => hp.1, hw.2⟩) hav
    refine ⟨c, hc, fun x hx => ?_⟩
    have hx1 : ‖s⁻¹ • (x - a)‖ = 1 := by rw [nunit, hx, inv_mul_cancel₀ hs.ne']
    have h3 := (hF (C₁ * δ) H (by positivity) i1 i2).1 hH.contDiffOn
      (fun y hy hy' => ⟨hH0 y, (hHV y ⟨hy, hy'⟩).2⟩) _ hx1
    have h4 := (hHV (s⁻¹ • (x - a)) ⟨by rw [hx1]; linarith only [hN'2],
      by rw [hx1]; linarith only [hN, hN']⟩).1
    rw [unit] at h4
    exact fin C₁ δ _ _ hC₁ hδ0.le d6 h4 h3
  · have hsub : annulus a (s / N) (N * s) ⊆ Metric.ball a (N * s) := fun x hx => hx.2
    have hw' := (hD η b hg.measurable hg.norm_le _ (isOpen_annulus a (s / N) (N * s))).2.2.2.2.2.2
      a (N * s) hsub w hw
    have hav := (hV η b ρ k e σ r δ a _ s hg d1 hs hside w hw').2
    obtain ⟨c, H, hc, hH, hH0, i1, i2, hHV⟩ := h2 η b ρ k e σ r δ a s hs hg d7 w
      (by rwa [eB]) hav
    refine ⟨c, hc, fun x hx => ?_⟩
    have hx1 : ‖s⁻¹ • (x - a)‖ ≤ 1 := by
      rw [nunit, inv_mul_le_iff₀ hs, mul_one]
      exact Metric.mem_closedBall.1 hx
    have h3 := (hF (C₂ * δ) H (by positivity) i1 i2).2 hH.contDiffOn
      (fun y hy => ⟨hH0 y, (hHV y (mem_ball_zero_iff.2 hy)).2⟩) _ hx1
    have h4 := (hHV (s⁻¹ • (x - a)) (mem_ball_zero_iff.2
      (by linarith only [hx1, hN, hN']))).1
    rw [unit] at h4
    exact fin C₂ δ _ _ hC₂ hδ0.le d8 h4 h3

end PlanarDrift
