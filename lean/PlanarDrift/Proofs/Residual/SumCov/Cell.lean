module

public import PlanarDrift.Proofs.Residual.LeadingB.True
public import PlanarDrift.Proofs.Residual.SumCov.Lattice
public import PlanarDrift.Proofs.Residual.SumCov.Fubini

/-! The variables `ξ̃_z = ∫ ẽ·𝓑(ω_z p)` of §11.4 for `u.CU.sumcov`, §11.4: the fields
`𝓑(ω_z p)` are the translates of one field and their sum is `𝓑p = p`, and the covariance of `ξ̃_0`
and `ξ̃_z` is a double integral of the covariances of `ẽ`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LatticeCov

variable {ω : Plane → ℝ} {σ : ℝ}

/-- `𝓑(ω p)`. -/
noncomputable def cellOp (σ : ℝ) (ω : Plane → ℝ) (p : Plane) : Plane → Plane :=
  resolventOp σ fun y => ω y • p

lemma contDiff_cell (hω : IsLatticeProfile ω) (p : Plane) (z : Plane) :
    ContDiff ℝ 2 fun y => ω (y - z) • p :=
  ((contDiff_infty.1 hω.test.contDiff 2).comp (contDiff_id.sub contDiff_const)).smul
    contDiff_const

lemma contDiff_cell_zero (hω : IsLatticeProfile ω) (p : Plane) : ContDiff ℝ 2 fun y => ω y • p :=
  (contDiff_infty.1 hω.test.contDiff 2).smul contDiff_const

lemma continuous_cellOp (hω : IsLatticeProfile ω) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (p : Plane) :
    Continuous (cellOp σ ω p) :=
  LeadingB.continuous_resolventOp (contDiff_cell_zero hω p) hσ

lemma hasCompactSupport_cellOp (hω : IsLatticeProfile ω) (σ : ℝ) (p : Plane) :
    HasCompactSupport (cellOp σ ω p) :=
  LeadingB.hasCompactSupport_resolventOp (contDiff_cell_zero hω p) hω.test.compact.smul_right σ

lemma norm_le_of_cellOp (hω : IsLatticeProfile ω) (p : Plane) {x : Plane}
    (hx : cellOp σ ω p x ≠ 0) : ‖x‖ ≤ 2 := by
  have h1 : x ∈ tsupport fun y => ω y • p := by
    by_contra h
    exact hx (LeadingB.resolventOp_eq_zero (contDiff_cell_zero hω p) σ h)
  have h2 : tsupport (fun y => ω y • p) ⊆ Metric.closedBall 0 2 :=
    closure_minimal (fun y hy => by
      simpa using LeadingB.norm_le_of_profile hω (left_ne_zero_of_smul hy))
      Metric.isClosed_closedBall
  simpa using h2 h1

lemma cellOp_translate (hω : IsLatticeProfile ω) (σ : ℝ) (p z x : Plane) :
    resolventOp σ (fun y => ω (y - z) • p) x = cellOp σ ω p (x - z) := by
  simpa only [cellOp, sub_eq_add_neg] using
    LeadingB.resolventOp_comp_add (contDiff_cell_zero hω p) σ (-z) x

/-- The operator is local. -/
lemma resolventOp_congr {φ ψ : Plane → Plane} (h : ContDiff ℝ 2 φ) (h' : ContDiff ℝ 2 ψ) (σ : ℝ)
    {x : Plane} (e : φ =ᶠ[𝓝 x] ψ) : resolventOp σ φ x = resolventOp σ ψ x := by
  rw [LeadingB.resolventOp_eq_sub h, LeadingB.resolventOp_eq_sub h', e.eq_of_nhds,
    e.fderiv.fderiv.eq_of_nhds]

/-- `∑_z 𝓑(ω_z p) = 𝓑p = p`, §11.4. -/
lemma finsum_cellOp (hω : IsLatticeProfile ω) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (p x : Plane)
    (i : Fin 2) : ∑ᶠ k : Fin 2 → ℤ, cellOp σ ω p (x - latticePoint k) i = p i := by
  set s := LeadingB.near x 3 with hs
  have hmem : ∀ y ∈ Metric.ball x 1, ∀ k : Fin 2 → ℤ, ‖y - latticePoint k‖ ≤ 2 → k ∈ s := by
    intro y hy k hk
    refine LeadingB.mem_near.2 fun i => ?_
    have h1 : ‖latticePoint k - x‖ ≤ 3 := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (latticePoint k) y x
      rw [norm_sub_rev (latticePoint k) y, ← dist_eq_norm y x] at h2
      linarith [Metric.mem_ball.1 hy]
    simpa [latticePoint] using (PiLp.norm_apply_le (latticePoint k - x) i).trans h1
  have h1 : ∑ᶠ k : Fin 2 → ℤ, cellOp σ ω p (x - latticePoint k) i =
      ∑ k ∈ s, cellOp σ ω p (x - latticePoint k) i := by
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    refine hmem x (Metric.mem_ball_self one_pos) k (norm_le_of_cellOp (σ := σ) hω p fun h => ?_)
    exact hk (by simp [h])
  have h2 : (fun y => ∑ k ∈ s, ω (y - latticePoint k) • p) =ᶠ[𝓝 x] fun _ => p := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := s) _ fun k hk =>
      hmem y hy k (LeadingB.norm_le_of_profile hω hk), hω.sum_eq_one, one_smul]
  have h3 := resolventOp_congr (ContDiff.sum fun k _ => contDiff_cell hω p (latticePoint k))
    contDiff_const σ h2
  rw [LeadingB.resolventOp_sum s (fun k _ => contDiff_cell hω p (latticePoint k)) hσ,
    LeadingB.resolventOp_const] at h3
  simp only [cellOp_translate hω] at h3
  rw [h1]
  simpa using congrArg (fun v : Plane => v i) h3

/-- The covariance of two components of the field. -/
lemma cov_inner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → Plane} (hX : ∀ i, MemLp (fun b => X b i) 2 μ)
    (hY : ∀ i, MemLp (fun b => Y b i) 2 μ) (v w : Plane) :
    cov[fun b => ⟪X b, v⟫, fun b => ⟪Y b, w⟫; μ] =
      ∑ i, ∑ j, v i * w j * cov[fun b => X b i, fun b => Y b j; μ] := by
  have e (x v : Plane) : ⟪x, v⟫ = ∑ i, v i * x i := by
    simp [PiLp.inner_apply]
  simp only [e]
  rw [covariance_fun_sum_fun_sum (fun i => (hX i).const_mul (v i))
    fun j => (hY j).const_mul (w j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

variable {S : Scales} {M : ℝ}

/-- The covariance of `ξ̃_0` and `ξ̃_z` as an integral. -/
lemma cov_trueCell (F : LeadingB.TrueFacts S M) (hω : IsLatticeProfile ω) (p : Plane)
    (z : Fin 2 → ℤ) :
    cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ] = ∫ q : Plane × Plane, ∑ i, ∑ j,
      cellOp S.σ ω p q.1 i * cellOp S.σ ω p (q.2 - latticePoint z) j *
        cov[fun b : Drift => S.trueField b q.1 i, fun b : Drift => S.trueField b q.2 j; S.μ] := by
  have hu := continuous_cellOp hω F.sigma p
  have hui := (hu.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_cellOp hω S.σ p)).norm.const_mul M
  have e (z : Fin 2 → ℤ) : S.trueCell ω p z = fun b : Drift =>
      ∫ y, ⟪S.trueField b y, cellOp S.σ ω p (y - latticePoint z)⟫ := by
    funext b
    simp only [Scales.trueCell, Scales.trueInt, cellOp_translate hω]
  have hz : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  have hm (z : Plane) : Measurable (Function.uncurry fun (b : Drift) y =>
      ⟪S.trueField b y, cellOp S.σ ω p (y - z)⟫) :=
    (F.cont.inner (hu.comp (continuous_snd.sub continuous_const))).measurable
  have hb (z : Plane) (b : Drift) (y : Plane) :
      |⟪S.trueField b y, cellOp S.σ ω p (y - z)⟫| ≤ M * ‖cellOp S.σ ω p (y - z)‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (F.bound b y) (norm_nonneg _))
  have hL (y : Plane) (i : Fin 2) : MemLp (fun b : Drift => S.trueField b y i) 2 S.μ :=
    MemLp.of_bound ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (F.cont_drift y)).aestronglyMeasurable M
      (.of_forall fun b => (PiLp.norm_apply_le _ i).trans (F.bound b y))
  rw [e, e, cov_integral (hm _) (hm _) (hui.comp_sub_right _) (hui.comp_sub_right _) (hb _) (hb _)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [hz, sub_zero]
  exact cov_inner (hL q.1) (hL q.2) _ _

end PlanarDrift.LatticeCov
