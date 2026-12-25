module

public import PlanarDrift.Defs.Basic

/-! Elementary facts on the open squares of `Defs/Basic.lean`, used in many sections of the paper:
convexity, the distance to the centre, the points of the closed square and the threefold square. -/

public section

namespace PlanarDrift.Basic

/-- An open square is convex. -/
theorem convex_openSquare (z : Plane) (l : ℝ) : Convex ℝ (openSquare z l) := by
  have : openSquare z l = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Metric.ball (z i) (l / 2) := by
    ext; simp [openSquare, Real.dist_eq]
  rw [this]
  exact convex_iInter fun i =>
    (convex_ball _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- A point of a square is at a distance at most the side from the centre. -/
theorem norm_sub_le_of_mem {z x : Plane} {l : ℝ} (hx : x ∈ openSquare z l) : ‖x - z‖ ≤ l := by
  have h : ‖x - z‖ ≤ |x 0 - z 0| + |x 1 - z 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]
  linarith [hx 0, hx 1]

/-- Two points of a square of side `l` are at distance at most `2 l`. -/
theorem norm_sub_le_two_mul_side {y u v : Plane} {l : ℝ} (hu : u ∈ openSquare y l)
    (hv : v ∈ openSquare y l) : ‖u - v‖ ≤ 2 * l := by
  have h := norm_sub_le_norm_sub_add_norm_sub u y v
  rw [norm_sub_rev y v] at h
  linarith [norm_sub_le_of_mem hu, norm_sub_le_of_mem hv]

/-- The coordinates of a point of the closed square. -/
theorem abs_le_of_mem_closure {z x : Plane} {l : ℝ} (hx : x ∈ closure (openSquare z l))
    (i : Fin 2) : |x i - z i| ≤ l / 2 := by
  have hc : IsClosed {y : Plane | |y i - z i| ≤ l / 2} :=
    isClosed_le ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const
  exact closure_minimal (fun y hy => (hy i).le) hc hx

/-- The closed square is in the open square of three times the side. -/
theorem closure_subset_triple (z : Plane) {l : ℝ} (hl : 0 < l) :
    closure (openSquare z l) ⊆ openSquare z (3 * l) := fun x hx i => by
  have := abs_le_of_mem_closure hx i
  linarith

/-- A bounded set is carried into the unit square by a dilation. -/
theorem exists_dilation {U : Set Plane} (hU : Bornology.IsBounded U) :
    ∃ K : ℝ, 1 ≤ K ∧ (K • ·) ⁻¹' U ⊆ openSquare (0 : Plane) 1 := by
  obtain ⟨M, hM⟩ := hU.exists_norm_le
  refine ⟨2 * |M| + 1, by linarith [abs_nonneg M], fun x hx i => ?_⟩
  have h1 := (PiLp.norm_apply_le ((2 * |M| + 1) • x) i).trans (hM _ hx)
  have h2 : (0 : ℝ) < 2 * |M| + 1 := by positivity
  rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg h2.le, Real.norm_eq_abs] at h1
  have h3 := le_abs_self M
  simp only [PiLp.zero_apply, sub_zero]
  by_contra h4
  have := mul_le_mul_of_nonneg_left (not_lt.1 h4) h2.le
  linarith

end PlanarDrift.Basic
