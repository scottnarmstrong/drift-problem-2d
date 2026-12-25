module

public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import PlanarDrift.Proofs.Model.Continuity.Measurable
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Model.KilledB.Local
public import PlanarDrift.Proofs.Model.Resolvent.Unique
public import PlanarDrift.Proofs.Residual.CovTail.Local
public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import PlanarDrift.Proofs.Residual.LeadingB.Numbers
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Statements.Flow.Main

/-! Target `Residual.CovTail`, `u.CU.covtail`, Step 3 of the proof of Lemma 11.8, §11.4:
the sum of `|cov[ξ̃_0, ξ̃_z]|` over `|z| > g⁻³` is at most `g`. Each covariance is at most
`C r₀² e^{-c|z|}`, and `r₀ ≤ e^{1/g}`. -/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace CovTail

open LeadingB

variable {S : Scales} {ω : Plane → ℝ} {p : Plane} {K₀ : ℝ}

/-- The field `𝓑(ω_z p)`. -/
@[expose] noncomputable def cellField (σ : ℝ) (ω : Plane → ℝ) (p : Plane) (z : Fin 2 → ℤ) :
    Plane → Plane := resolventOp σ fun y => ω (y - latticePoint z) • p

lemma bump_cellField (hω : IsLatticeProfile ω)
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K₀) (hp : ‖p‖ = 1) {σ : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (z : Fin 2 → ℤ) :
    Bump (cellField σ ω p z) (latticePoint z) (28 * K₀) := by
  have h : IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (K₀ * 1))
      (fun y => ω (y - latticePoint z) • p) := by
    refine isCkTest_cell hω hK (f := fun _ => p) contDiff_const z zero_le_one fun y _ i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [norm_iteratedFDeriv_zero, hp]
    · rw [iteratedFDeriv_const_of_ne hi.ne']
      simp
  have h2 : ContDiff ℝ 2 fun y => ω (y - latticePoint z) • p := h.contDiff
  refine ⟨continuous_resolventOp h2 hσ, fun y => ?_, fun y hy => ?_⟩
  · have h3 := h.bound 0 (by norm_num) y
    have h4 := h.bound 2 le_rfl y
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h3
    rw [one_pow, one_mul] at h4
    refine (norm_resolventOp_le h2 hσ y).trans ?_
    linarith
  · have h3 : y ∈ openSquare (latticePoint z) 4 := by
      by_contra h'
      exact hy (resolventOp_eq_zero h2 _ fun h'' => h' (h.support h''))
    have h4 (i : Fin 2) : (y i - latticePoint z i) ^ 2 ≤ 2 ^ 2 :=
      sq_le_sq' (by linarith [(abs_lt.1 (h3 i)).1]) (by linarith [(abs_lt.1 (h3 i)).2])
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [h4 0, h4 1]

/-- The function `F_z` of §11.4. -/
@[expose] noncomputable def cellSource (S : Scales) (ω : Plane → ℝ) (p : Plane)
    (z : Fin 2 → ℤ) : Drift → Plane → ℝ := source S.η S.r₀ (cellField S.σ ω p z)

lemma isSource_cell {M : ℝ} {z : Fin 2 → ℤ}
    (h : Bump (cellField S.σ ω p z) (latticePoint z) M) (hη : S.η ∈ Icc (0 : ℝ) 1)
    (hr : 0 < S.r₀) :
    IsSource S.r₀ (3 * M * expMass / S.r₀) (latticePoint z) (cellSource S ω p z) :=
  ⟨measurable_source h _ _, fun b y => abs_source_le h hη hr b y,
    fun _ hU b => source_cut hU b⟩

lemma trueCell_eq {M : ℝ} {z : Fin 2 → ℤ}
    (h : Bump (cellField S.σ ω p z) (latticePoint z) M) (hη : S.η ∈ Icc (0 : ℝ) 1)
    (hr : 0 < S.r₀) : S.trueCell ω p z = full S.η S.r₀ (cellSource S ω p z) :=
  funext fun b => integral_residual_eq h hη hr b

/-- Two disks of radius `r|z|/3` with the centres `0` and `r z`. -/
lemma one_le_dist {r : ℝ} (hr : 1 ≤ r) {z : Plane} (hz : 6 ≤ ‖z‖) :
    ∀ x ∈ ball (r • (0 : Plane)) (‖z‖ / 3 * r), ∀ y ∈ ball (r • z) (‖z‖ / 3 * r),
      1 ≤ dist x y := by
  intro x hx y hy
  rw [smul_zero, mem_ball, dist_zero_right] at hx
  rw [mem_ball, dist_eq_norm] at hy
  have h1 : ‖r • z‖ ≤ ‖x‖ + dist x y + ‖y - r • z‖ := by
    have e : r • z = x - (x - y) - (y - r • z) := by abel
    calc ‖r • z‖ = ‖x - (x - y) - (y - r • z)‖ := by rw [← e]
      _ ≤ ‖x - (x - y)‖ + ‖y - r • z‖ := norm_sub_le _ _
      _ ≤ _ := by rw [dist_eq_norm]; gcongr; exact norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
  nlinarith

/-- `|cov[ξ̃_0, ξ̃_z]| ≤ C r₀² e^{-c|z|}`, §11.4. -/
lemma abs_cov_cell_le (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hLoc : Killed.Local.Stmt) (hμ : IsDriftLaw S.μ S.Q) {C c κ : ℝ}
    (hD : Displaced S.μ S.η S.r₀ C c) (hC : 0 ≤ C) (hη : S.η ∈ Icc (0 : ℝ) 1) (hr : 1 ≤ S.r₀)
    (hσ : S.σ ∈ Icc (1 / 2 : ℝ) 2) (hκ : 0 < κ) (hκc : 4 * κ ≤ c) (hκ8 : 8 * κ ≤ 1)
    (hω : IsLatticeProfile ω)
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K₀) (hp : ‖p‖ = 1) {z : Fin 2 → ℤ}
    (hz : 6 ≤ ‖latticePoint z‖) :
    |cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]| ≤
      3 * (√(8 * (C + 1)) * expInt (κ / 2) * (3 * (28 * K₀) * expMass)) ^ 2 * S.r₀ ^ 2 *
        Real.exp (-(κ / 12 * ‖latticePoint z‖)) := by
  have hr0 : 0 < S.r₀ := by linarith
  have h0 := bump_cellField hω hK hp hσ 0
  have h1 := bump_cellField hω hK hp hσ z
  have e0 : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  rw [trueCell_eq h0 hη hr0, trueCell_eq h1 hη hr0]
  refine (abs_cov_full_le hM hS hO hLoc hμ hD hC hη.1 hr0 hκ hκc hκ8 (isSource_cell h0 hη hr0)
    (isSource_cell h1 hη hr0) (d := ‖latticePoint z‖ / 3) (by linarith) ?_).trans_eq ?_
  · rw [e0]
    exact one_le_dist hr hz
  · rw [show κ / 4 * (‖latticePoint z‖ / 3) = κ / 12 * ‖latticePoint z‖ by ring]
    field_simp

/-- Proposition 4.5 at the length `r₀`, under the standing assumptions. -/
lemma standing_displaced (hF : Flow.Displacement.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ A : ℝ,
      Standing μ Q A fun S _ => 1 ≤ S.r₀ → Induction S.μ S.Q S.η S.Cst S.P S.r₀ →
        Displaced S.μ S.η S.r₀ C c := by
  obtain ⟨C, c, P₀, hc, h⟩ := hF μ Q hμ
  refine ⟨|C|, c, abs_nonneg C, hc, fun A => ⟨P₀, fun Cst P hCst hP => ?_⟩⟩
  obtain ⟨η₀, hη₀, h⟩ := h Cst P hCst hP
  refine ⟨1, η₀, le_rfl, hη₀, fun η hη R _ _ r _ h1 hI n hn x => ?_⟩
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := h η hη _ h1 hI _ ⟨h1, by linarith⟩ n hn x
  refine ⟨F, hF1, hF2, hF3, hF4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  exact le_abs_self C

/-- The sum of the exponential bounds. -/
lemma tail_sum {B β K : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (hK : 100 ≤ K) (hKβ : β⁻¹ ≤ K)
    (hKB : B * ∑' z : Fin 2 → ℤ, Real.exp (-(β * ‖latticePoint z‖)) ≤ K) (hQ : 0 < S.Q)
    (N : Numbers S K) {q : (Fin 2 → ℤ) → ℝ}
    (hq : ∀ z, 6 ≤ ‖latticePoint z‖ →
      |q z| ≤ B * S.r₀ ^ 2 * Real.exp (-(2 * β * ‖latticePoint z‖))) :
    Summable ({z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator fun z => |q z|) ∧
      ∑' z, {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator (fun z => |q z|) z ≤ S.g := by
  have hg := N.g_pos
  have hK0 : 0 < K := by linarith
  have hu : K ≤ S.g⁻¹ := by
    rw [le_inv_comm₀ hK0 hg, ← one_div, le_div_iff₀ hK0]
    linarith [N.small]
  have e3 : S.g ^ (-3 : ℝ) = S.g⁻¹ ^ 3 := by
    rw [Real.rpow_neg hg.le, inv_pow]; norm_cast
  have hu3 : S.g⁻¹ ≤ S.g⁻¹ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  set D := B * Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) with hD
  have hle (z : Fin 2 → ℤ) : {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
      (fun z => |q z|) z ≤ D * Real.exp (-(β * ‖latticePoint z‖)) := by
    by_cases hz : S.g ^ (-3 : ℝ) < ‖latticePoint z‖
    · rw [indicator_of_mem (by exact hz)]
      rw [e3] at hz
      refine (hq z (by linarith)).trans ?_
      have h1 : S.r₀ ^ 2 ≤ Real.exp (2 * S.g⁻¹) := by
        have := pow_le_pow_left₀ (by linarith [N.one_le_r₀]) (N.r₀_le_exp hQ) 2
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
      have h2 : K⁻¹ ≤ β := inv_le_of_inv_le₀ hβ hKβ
      have h3 : K⁻¹ * S.g⁻¹ ^ 3 ≤ β * ‖latticePoint z‖ := by gcongr
      calc _ ≤ B * Real.exp (2 * S.g⁻¹) * Real.exp (-(2 * β * ‖latticePoint z‖)) := by gcongr
        _ ≤ B * Real.exp (2 * S.g⁻¹) *
            Real.exp (-(K⁻¹ * S.g⁻¹ ^ 3) + -(β * ‖latticePoint z‖)) := by
            gcongr
            linarith
        _ = _ := by rw [hD, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    · rw [indicator_of_notMem (by exact hz)]
      positivity
  have hs := (LatticeBg.summable_exp hβ).mul_left D
  have h0 (z : Fin 2 → ℤ) : 0 ≤ {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
      (fun z => |q z|) z := indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hs' := Summable.of_nonneg_of_le h0 hle hs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left]
  calc _ = (B * ∑' z : Fin 2 → ℤ, Real.exp (-(β * ‖latticePoint z‖))) *
        Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) := by rw [hD]; ring
    _ ≤ K * Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) := by gcongr
    _ ≤ S.g := N.covtail (by linarith)

end CovTail

open CovTail LeadingB in
/-- `u.CU.covtail`, §11.4. -/
theorem Residual.CovTail.proof_of (hpar : Residual.Params.Stmt) (hF : Flow.Displacement.Stmt) :
    Residual.CovTail.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨K₀, -, hKb⟩ := exists_profile_bound hω
  obtain ⟨C, c, hC, hc, hD⟩ := standing_displaced hF hμ
  set κ := min (c / 4) (1 / 8) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκc : 4 * κ ≤ c := by linarith [min_le_left (c / 4) (1 / 8)]
  have hκ8 : 8 * κ ≤ 1 := by linarith [min_le_right (c / 4) (1 / 8)]
  set B := 3 * (√(8 * (C + 1)) * expInt (κ / 2) * (3 * (28 * K₀) * expMass)) ^ 2 with hB
  set L := ∑' z : Fin 2 → ℤ, Real.exp (-(κ / 24 * ‖latticePoint z‖)) with hL
  set K := max 100 (max (κ / 24)⁻¹ (B * L)) with hK
  have hK1 : 100 ≤ K := le_max_left _ _
  refine ⟨100, fun A hA => ?_⟩
  refine standing_mono hμ (standing_and (standing_numbers Residual.SmallPower.proof hpar hμ
    (by linarith : 1 ≤ K) hA) (hD A)) ?_
  rintro S - - hSl ⟨N, hDS⟩ p hp
  refine tail_sum (B := B) (β := κ / 24) (by positivity) (by positivity) hK1
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hSl.nondegenerate N fun z hz => ?_
  have h := abs_cov_cell_le (Model.Measurable.proof_of Resolvent.Born.proof) Killed.Solves.proof
    (Killed.Order.proof_of Killed.Solves.proof Resolvent.Law.proof Resolvent.Solves.proof
      Resolvent.Unique.proof) (Killed.Local.proof_of Killed.Solves.proof Killed.Adjoint.proof)
    hSl (hDS N.one_le_r₀ N.ind) hC
    ⟨N.eta_mem.1.le, N.eta_mem.2⟩ N.one_le_r₀ N.sigma hκ0 hκc hκ8 hω hKb hp hz
  rwa [show κ / 12 = 2 * (κ / 24) by ring] at h

end PlanarDrift
