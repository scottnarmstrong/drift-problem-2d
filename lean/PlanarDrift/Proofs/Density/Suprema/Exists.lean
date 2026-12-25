module

public import PlanarDrift.Proofs.Bg.Hoelder.DriftHolder
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Density.Suprema.Harnack
public import PlanarDrift.Proofs.Good.Exit.Comparison
public import PlanarDrift.Statements.Model.Killed

/-! Existence of positive solutions of `𝓛* w = 0` with zero flux in bounded open sets, for
`Density.SupMeasurable` (§4.4, §9.2). In a disk take the solution with boundary values one; it is
nonnegative by the comparison principle and it is not zero. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

/-- A solution in `H¹(U)` of the adjoint equation has a continuous version. -/
theorem exists_continuous_version {η : ℝ} (hη : 0 ≤ η) {b : Plane → Plane} (hbm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1 U u p)
    (h : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x + (η * u x) • b x, ∇ φ x⟫ = 0) :
    ∃ v, v =ᵐ[volume.restrict U] u ∧ IsAdjointSol η b U v p := by
  obtain ⟨α, C, -, -, hC⟩ := Bg.DriftHolder.proof 0
  obtain ⟨v, hvc, hvu, -⟩ := hC U (fun x => η • b x) (fun _ => 0) p u 0 η hU
    (hbm.const_smul η).aestronglyMeasurable aestronglyMeasurable_const (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, norm_zero]
      exact ⟨mul_le_of_le_one_right hη (hb x), hη⟩)
    (fun z l hz => hu.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hz))
    (fun z l _ => MemLp.zero') (fun φ hφ => by
      simp only [inner_zero_left, zero_mul, add_zero, Pi.zero_apply, integral_zero]
      rw [← h φ hφ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_smul, mul_comm η])
  refine ⟨v, hvu, hvc, fun z l hz => ?_, fun φ hφ => ?_⟩
  · have hs : openSquare z l ⊆ U := subset_closure.trans hz
    exact (hu.mono (Spaces.isOpen_openSquare z l) hs).congr_ae
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hs hvu)) (EventuallyEq.refl _ _)
  · rw [← h φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hvu] with x hx
    rw [hx]

/-- In a disk there is a positive solution in `H¹`. -/
theorem exists_posSol_ball (hD : Killed.Data.Stmt) (hC : Good.Comparison.Stmt) {η : ℝ}
    (hη : 0 ≤ η) {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (y : Plane)
    {r : ℝ} (hr : 0 < r) : ∃ w p, IsH1 (ball y r) w p ∧ IsAdjointSol η b (ball y r) w p ∧
      ∀ x ∈ ball y r, 0 < w x := by
  have hfin : IsFiniteMeasure (volume.restrict (ball y r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IsH1 (ball y r) (fun _ => (1 : ℝ)) 0 := IsH1.const 1
  rcases hη.eq_or_lt with rfl | hη'
  · exact ⟨fun _ => 1, 0, h1, ⟨continuousOn_const, fun z l hz =>
      h1.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hz), fun φ _ => by simp⟩,
      fun _ _ => one_pos⟩
  obtain ⟨⟨K, hK⟩, -⟩ := hD (ball y r) η 0 0 isOpen_ball isBounded_ball le_rfl (Or.inr rfl)
  obtain ⟨u, p, hu, -, -⟩ := hK b hbm hb 0 0 _ _ MemLp.zero MemLp.zero h1
  have heq : ∀ φ, IsTest (ball y r) φ →
      ∫ x in ball y r, ⟪p x + (η * u x) • b x, ∇ φ x⟫ = 0 := fun φ hφ => by
    simpa using hu.eqn φ hφ
  have hneg : ∃ r', IsH10 (ball y r) (fun x => max (-u x) 0) r' := by
    have h2 := (Bg.PositivePart.proof _ isOpen_ball _ _).2 hu.boundary.neg
    have h3 := (Bg.PositivePart.proof _ isOpen_ball _ _).1 hu.isH1.neg
    refine ⟨_, Bg.H10Sandwich.proof _ isOpen_ball _ _ _ _ h3 h2 (ae_of_all _ fun x => ?_)⟩
    simp only [Pi.neg_apply]
    exact ⟨le_max_right _ _, max_le_max (by linarith) le_rfl⟩
  have hnn : ∀ᵐ x ∂volume.restrict (ball y r), 0 ≤ u x :=
    hC _ η b 0 isOpen_ball isBounded_ball hη' hbm hb le_rfl u p hu.isH1
      (fun φ hφ _ => by simpa using (heq φ hφ).ge) hneg
  obtain ⟨v, hvu, hv⟩ := exists_continuous_version hη hbm hb isOpen_ball hu.isH1 heq
  have hvn : ∀ x ∈ ball y r, 0 ≤ v x := nonneg_of_ae_nonneg isOpen_ball hv.continuousOn (by
    filter_upwards [hvu, hnn] with x h h'
    rwa [h])
  refine ⟨v, p, hu.isH1.congr_ae hvu.symm (EventuallyEq.refl _ _), hv, ?_⟩
  refine (zero_or_pos hη isOpen_ball (convex_ball y r).isPreconnected hbm hb hv hvn).resolve_left
    fun h0 => ?_
  have hu0 : u =ᵐ[volume.restrict (ball y r)] 0 := by
    filter_upwards [hvu, ae_restrict_mem measurableSet_ball] with x h h'
    rw [← h, h0 x h', Pi.zero_apply]
  have hp0 : p =ᵐ[volume.restrict (ball y r)] 0 :=
    IsH1.grad_unique isOpen_ball (hu.isH1.congr_ae hu0 (EventuallyEq.refl _ _)) IsH1.zero
  have h2 : IsH10 (ball y r) (fun _ => (-1 : ℝ)) 0 := hu.boundary.congr_ae (by
    filter_upwards [hu0] with x hx
    simp [hx]) (by
    filter_upwards [hp0] with x hx
    simp [hx])
  obtain ⟨C, -, hP⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hsub⟩ : ∃ l : ℝ, 0 < l ∧ ball y r ⊆ openSquare y l :=
    ⟨2 * r, by linarith, fun x hx i => by
      have h := PiLp.norm_apply_le (x - y) i
      rw [mem_ball, dist_eq_norm] at hx
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h
      linarith⟩
  have h3 := (hP y l hl _ _).1 _ isOpen_ball hsub h2
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero, neg_one_sq, integral_const, smul_eq_mul, mul_one] at h3
  have h4 : 0 < (volume.restrict (ball y r)).real univ := by
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  linarith

/-- In a bounded open set there are positive solutions with zero flux. -/
theorem exists_fluxSols (hD : Killed.Data.Stmt) (hC : Good.Comparison.Stmt) {η : ℝ}
    (hη : 0 ≤ η) {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) {V : Set Plane}
    (hV : Bornology.IsBounded V) : (fluxSols η b V).Nonempty := by
  obtain ⟨r, hr, hsub⟩ := hV.subset_ball_lt 0 0
  obtain ⟨w, p, -, hw, hpos⟩ := exists_posSol_ball hD hC hη hbm hb 0 hr
  have h : w ∈ fluxSols η b (ball 0 r) := by
    rw [fluxSols_ball]
    exact ⟨⟨p, hw⟩, hpos⟩
  exact ⟨w, fluxSols.mono isOpen_ball hsub h⟩

theorem fluxSols_subset (η : ℝ) (b : Plane → Plane) (V : Set Plane) :
    fluxSols η b V ⊆ posSols η b V :=
  fun _ hw => ⟨hw.1.imp fun _ hp => hp.1, hw.2⟩

end DensitySup

end PlanarDrift
