module

public import PlanarDrift.Proofs.Density.ShellB.Tiles
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Model1

/-! `u.s910.agree`, (9.19), Step 3 of Proposition 9.7, §9.3: on the event `𝒢` the increment
of every positive solution with zero flux in `V_j` is `Y` up to `C g`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift

namespace DensShellB

variable {η Q C CE K δ₀ : ℝ} {j : ℕ} {μ : Measure Drift} {b : Drift}

/-- The increments of two solutions whose quotient is almost constant, §9.3. -/
lemma abs_increment_sub_le (hW : Density.ShellWeight.Stmt) (H : Num η Q C j) {w w' : Plane → ℝ}
    (hc : ContinuousOn w (ring η Q j)) (hpos : ∀ x ∈ ring η Q j, 0 < w x)
    (hc' : ContinuousOn w' (ring η Q j)) (hpos' : ∀ x ∈ ring η Q j, 0 < w' x)
    (hK : ∀ x ∈ ring η Q j, ∀ x' ∈ ring η Q j,
      |Real.log (w x / w' x) - Real.log (w x' / w' x')| ≤ K) :
    |(∫ a, shellWeight η Q j a * logMean (shellTile η Q j) a w) -
      ∫ a, shellWeight η Q j a * logMean (shellTile η Q j) a w'| ≤ 2 * K := by
  have hh := zero_lt_one.trans_le H.tile_ge
  have hr := H.radius_ge
  have hr' := H.radius_le
  obtain ⟨x₀, hx₀⟩ : (ring η Q j).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (shellRadius η Q j), ?_⟩
    have : ‖(EuclideanSpace.single 0 (shellRadius η Q j) : Plane)‖ = shellRadius η Q j := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    constructor <;> rw [this] <;> linarith
  refine (isWeight_shell hW H).abs_integral_sub_le (integrable_logMean hW H hc hpos)
    (integrable_logMean hW H hc' hpos') (c := Real.log (w x₀ / w' x₀)) fun a ha => ?_
  have hs := H.closedBall_subset_ring ha
  refine abs_average_sub_average_le hh
    ((hc.mono hs).log fun x hx => (hpos x (hs hx)).ne')
    ((hc'.mono hs).log fun x hx => (hpos' x (hs hx)).ne') fun x hx => ?_
  rw [← Real.log_div (hpos x (hs hx)).ne' (hpos' x (hs hx)).ne']
  exact hK x (hs hx) _ hx₀

end DensShellB

open DensShellB

/-- `u.s910.agree`, (9.19), §9.3. -/
theorem Density.ShellAgree.proof_of (hG : Density.ShellLengths.Stmt)
    (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt) :
    Density.ShellAgree.Stmt := by
  have hV := Density.SolutionRules.proof
  have hR := Density.Ring.proof
  have hD := Gauge.Density.proof
  intro CE
  obtain ⟨C, γ, hC, hγ, hN⟩ := exists_num hG
  obtain ⟨γ', hγ', hsm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_log_pow_mul_rpow_le CE 1 (a := 0) (b := -1) (by norm_num))
  have hγ' : 0 < γ' := hγ'
  refine ⟨8 * CE, min γ (γ' / 2), by positivity, ?_⟩
  intro μ η Q δ₀ j b hη hQ hγ1 hT σ hσ
  have H := hN η Q hη hQ (hγ1.trans (min_le_left _ _)) j
  have hsmall : CE * Real.log (shellCoupling η Q j)⁻¹ ≤ (shellCoupling η Q j)⁻¹ := by
    have h1 : shellCoupling η Q j < γ' := by
      have := (coupling_le_one' hη hQ (shellRadius η Q j)).trans (hγ1.trans (min_le_right _ _))
      exact lt_of_le_of_lt this (by linarith)
    have h2 := hsm ⟨H.pos, h1⟩
    simpa [Real.rpow_neg_one] using h2
  obtain ⟨u, hu⟩ := exists_isClose hR hD hV hL H hη hQ hsmall hT
  have hsh := isOpen_shell η Q j
  have hu' : u ∈ fluxSols η b (shell η Q j) :=
    (hV η b b.measurable_coe b.norm_value_le _ hsh).2.2.2.2.2.2 _ _ H.shell_subset u hu.mem
  have hcu := hu.continuousOn.mono H.ring_subset
  have hpu : ∀ x ∈ DensShellB.ring η Q j, 0 < u x := fun x hx => hu.mem.2 x (H.ring_subset hx)
  have hY := (isWeight_shell hW H).abs_integral_sub_le (c := 0)
    (hu.integrable_integrand hR hD hL hW H hη hQ) (integrable_logMean hW H hcu hpu)
    fun a ha => by rw [sub_zero]; exact hu.integrand ha
  rw [← shellModel_eq] at hY
  refine csSup_le (Set.Nonempty.image _ ⟨u, hu'⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, hp, -⟩ := hw.1
  have hcw := hp.continuousOn.mono H.ring_subset_shell
  have hpw : ∀ x ∈ DensShellB.ring η Q j, 0 < w x := fun x hx => hw.2 x (H.ring_subset_shell hx)
  have hI := abs_increment_sub_le hW H hcw hpw hcu hpu fun x hx x' hx' =>
    hT.ratio w hw u hu' x x' hx hx'
  change σ * _ ≤ _
  rw [ringLogMean_sub_eq hW H hcw hpw]
  rw [abs_le] at hI hY
  rcases hσ with rfl | rfl
  · linarith [hI.1, hI.2, hY.1, hY.2]
  · linarith [hI.1, hI.2, hY.1, hY.2]

end PlanarDrift
