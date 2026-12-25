module

public import PlanarDrift.Statements.Good.Exit

/-! Target `Good.Disk` (`u.s8.disk`, used at §8.3): disks and annuli are Lipschitz domains. Near a
point of the circle with radius `R` the circle is, in coordinates with the centre on the vertical
axis, the graph of `√(R² - s²)`. -/

public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

/-- Half of the circle as the graph of a Lipschitz function on the line. -/
noncomputable def arc (R s : ℝ) : ℝ := √(R ^ 2 - max (-(R / 2)) (min s (R / 2)) ^ 2)

theorem lipschitzWith_arc {R : ℝ} (hR : 0 < R) : LipschitzWith 1 (arc R) := by
  have hc : LipschitzWith 1 (fun s : ℝ => max (-(R / 2)) (min s (R / 2))) :=
    (LipschitzWith.id.min_const (R / 2)).const_max (-(R / 2))
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h1 := hc.dist_le_mul s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1 ⊢
  refine le_trans ?_ h1
  have hb : ∀ u : ℝ, |max (-(R / 2)) (min u (R / 2))| ≤ R / 2 := fun u =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have ha := hb s
  have hb := hb t
  unfold arc
  set a := max (-(R / 2)) (min s (R / 2))
  set b := max (-(R / 2)) (min t (R / 2))
  have h2 : ∀ {c : ℝ}, |c| ≤ R / 2 → 0 ≤ R ^ 2 - c ^ 2 ∧ R / 2 ≤ √(R ^ 2 - c ^ 2) := by
    intro c hc
    have h3 : c ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
    refine ⟨by nlinarith, Real.le_sqrt_of_sq_le (by nlinarith)⟩
  obtain ⟨p1, q1⟩ := h2 ha
  obtain ⟨p2, q2⟩ := h2 hb
  have e1 : (√(R ^ 2 - a ^ 2) - √(R ^ 2 - b ^ 2)) * (√(R ^ 2 - a ^ 2) + √(R ^ 2 - b ^ 2)) =
      -((a - b) * (a + b)) := by
    linear_combination Real.sq_sqrt p1 - Real.sq_sqrt p2
  have e2 := congrArg abs e1
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ √(R ^ 2 - a ^ 2) +
    √(R ^ 2 - b ^ 2))] at e2
  have h4 : |a + b| ≤ R := (abs_add_le _ _).trans (by linarith)
  refine le_of_mul_le_mul_right ?_ hR
  calc |√(R ^ 2 - a ^ 2) - √(R ^ 2 - b ^ 2)| * R
      ≤ |√(R ^ 2 - a ^ 2) - √(R ^ 2 - b ^ 2)| * (√(R ^ 2 - a ^ 2) + √(R ^ 2 - b ^ 2)) := by
        gcongr
        linarith
    _ = |a - b| * |a + b| := e2
    _ ≤ |a - b| * R := by gcongr

theorem exists_isometry {v w : Plane} (h : ‖v‖ = ‖w‖) : ∃ O : Plane ≃ₗᵢ[ℝ] Plane, O v = w :=
  ⟨_, Submodule.reflection_sub h⟩

theorem norm_sq_coord (y : Plane) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- In coordinates in which the centre is at height `c = ± R`. -/
theorem exists_coord {x z : Plane} {R c : ℝ} (hz : dist z x = R) (hR : 0 < R) (hc : |c| = R) :
    ∃ O : Plane ≃ₗᵢ[ℝ] Plane, ∀ y, dist y z < R / 2 →
      dist y x ^ 2 = O (y - z) 0 ^ 2 + (O (y - z) 1 + c) ^ 2 ∧
      arc R (O (y - z) 0) ^ 2 = R ^ 2 - O (y - z) 0 ^ 2 ∧ |O (y - z) 1| < R / 2 := by
  obtain ⟨O, hO⟩ := exists_isometry (v := z - x) (w := EuclideanSpace.single 1 c) (by
    rw [← dist_eq_norm, hz, PiLp.norm_single, Real.norm_eq_abs, hc])
  refine ⟨O, fun y hy => ?_⟩
  have hd : ∀ i : Fin 2, |O (y - z) i| < R / 2 := fun i => by
    have h1 := PiLp.norm_apply_le (O (y - z)) i
    rw [O.norm_map, ← dist_eq_norm, Real.norm_eq_abs] at h1
    exact h1.trans_lt hy
  refine ⟨?_, ?_, hd 1⟩
  · rw [dist_eq_norm, ← O.norm_map, show y - x = (y - z) + (z - x) by abel, map_add, hO,
      norm_sq_coord]
    simp
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hd 0)
    rw [arc, min_eq_left h2.le, max_eq_right h1.le, Real.sq_sqrt (by nlinarith)]

theorem graph_inside {x z : Plane} {R : ℝ} (hz : dist z x = R) (hR : 0 < R) :
    ∃ (O : Plane ≃ₗᵢ[ℝ] Plane) (γ : ℝ → ℝ), LipschitzWith 1 γ ∧
      ∀ y, dist y z < R / 2 → (dist y x < R ↔ γ (O (y - z) 0) < O (y - z) 1) := by
  obtain ⟨O, hO⟩ := exists_coord (c := -R) hz hR (by rw [abs_neg, abs_of_pos hR])
  refine ⟨O, fun s => R - arc R s, LipschitzWith.of_dist_le_mul fun s t => ?_, fun y hy => ?_⟩
  · rw [dist_sub_left]
    exact (lipschitzWith_arc hR).dist_le_mul s t
  · obtain ⟨h1, h2, h3⟩ := hO y hy
    have h4 : 0 ≤ arc R (O (y - z) 0) := Real.sqrt_nonneg _
    have h5 := abs_lt.1 h3
    rw [← sq_lt_sq₀ dist_nonneg hR.le, h1, sub_lt_comm, ← sq_lt_sq₀ (by linarith) h4, h2]
    constructor <;> intro h <;> nlinarith

theorem graph_outside {x z : Plane} {R : ℝ} (hz : dist z x = R) (hR : 0 < R) :
    ∃ (O : Plane ≃ₗᵢ[ℝ] Plane) (γ : ℝ → ℝ), LipschitzWith 1 γ ∧
      ∀ y, dist y z < R / 2 → (R < dist y x ↔ γ (O (y - z) 0) < O (y - z) 1) := by
  obtain ⟨O, hO⟩ := exists_coord (c := R) hz hR (abs_of_pos hR)
  refine ⟨O, fun s => arc R s - R, LipschitzWith.of_dist_le_mul fun s t => ?_, fun y hy => ?_⟩
  · rw [dist_sub_right]
    exact (lipschitzWith_arc hR).dist_le_mul s t
  · obtain ⟨h1, h2, h3⟩ := hO y hy
    have h4 : 0 ≤ arc R (O (y - z) 0) := Real.sqrt_nonneg _
    have h5 := abs_lt.1 h3
    rw [← sq_lt_sq₀ hR.le dist_nonneg, h1, sub_lt_iff_lt_add, ← sq_lt_sq₀ h4 (by linarith), h2]
    constructor <;> intro h <;> nlinarith

end GoodExit

open GoodExit in
/-- `u.s8.disk`, used at §8.3. -/
theorem Good.Disk.proof : Good.Disk.Stmt := by
  intro x R hR
  refine ⟨⟨isOpen_ball, isBounded_ball, fun z hz => ?_⟩, fun R' hR' hlt => ?_⟩
  · obtain ⟨O, γ, hγ, h⟩ := graph_inside (frontier_ball_subset_sphere hz) hR
    exact ⟨O, R / 2, 1, γ, by positivity, hγ, h⟩
  · have hc : Continuous fun y : Plane => dist y x := by fun_prop
    have ho : IsOpen (annulus x R' R) := isOpen_Ioo.preimage hc
    refine ⟨ho, (isBounded_ball (x := x) (r := R)).subset fun y hy => mem_ball.2 hy.2,
      fun z hz => ?_⟩
    have h1 : dist z x ∈ Icc R' R :=
      closure_minimal (t := {y | dist y x ∈ Icc R' R}) (fun y hy => ⟨hy.1.le, hy.2.le⟩)
        (isClosed_Icc.preimage hc) hz.1
    have h2 : z ∉ annulus x R' R := fun h => hz.2 (ho.interior_eq.symm ▸ h)
    rcases h1.1.eq_or_lt with h | h
    · obtain ⟨O, γ, hγ, hO⟩ := graph_outside h.symm hR'
      refine ⟨O, min (R' / 2) (R - R'), 1, γ, lt_min (by positivity) (by linarith), hγ,
        fun y hy => ?_⟩
      rw [← hO y (hy.trans_le (min_le_left _ _))]
      refine ⟨fun h => h.1, fun h' => ⟨h', ?_⟩⟩
      linarith [dist_triangle y z x, hy.trans_le (min_le_right _ _)]
    · have h3 : dist z x = R := h1.2.antisymm (not_lt.1 fun h' => h2 ⟨h, h'⟩)
      obtain ⟨O, γ, hγ, hO⟩ := graph_inside h3 hR
      refine ⟨O, min (R / 2) (R - R'), 1, γ, lt_min (by positivity) (by linarith), hγ,
        fun y hy => ?_⟩
      rw [← hO y (hy.trans_le (min_le_left _ _))]
      refine ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
      linarith [dist_triangle z y x, dist_comm z y, hy.trans_le (min_le_right _ _)]

end PlanarDrift
