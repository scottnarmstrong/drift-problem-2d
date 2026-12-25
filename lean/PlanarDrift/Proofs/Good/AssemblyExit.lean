module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Good.AssemblyExitUniform
public import PlanarDrift.Statements.Good.Exit
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Section 8, assembly of Proposition 8.8 (ii), (iii), §8.3. In a square of side `8s`
the disk of radius `4s` and the annulus `{s/2 < |y-x| < 2s}` are fixed domains; the limits are
`(16s² - |y-x|²)/(4σ)` and `log(2s/|y-x|)/log 4`, and `exit_uniform` compares with them. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### Tools -/

/-- The norms of two points of a small square. -/
theorem abs_norm_sub_norm_le_of_mem {y₀ y : Plane} {t : ℝ} (hy : y ∈ openSquare y₀ t) :
    |‖y‖ - ‖y₀‖| ≤ t := (abs_norm_sub_norm_le _ _).trans (Basic.norm_sub_le_of_mem hy)

theorem ball_subset_openSquare {R : ℝ} (hR : R ≤ 1 / 2) : ball (0 : Plane) R ⊆ openSquare 0 1 := by
  intro y hy i
  have h1 := PiLp.norm_apply_le y i
  have h2 := mem_ball_zero_iff.1 hy
  rw [Real.norm_eq_abs] at h1
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- Null sets under the change of units. -/
theorem ae_of_ae_affine {V : Set Plane} (x : Plane) {l : ℝ} (hl : 0 < l) {P : Plane → Prop}
    (h : ∀ᵐ y ∂volume.restrict ((fun y : Plane => x + l • y) ⁻¹' V), P (x + l • y)) :
    ∀ᵐ y ∂volume.restrict V, P y := by
  have h1 := (Spaces.measurableEmbedding_affine x hl.ne').ae_map_iff.2 h
  rw [Spaces.map_affine_restrict x hl.ne'] at h1
  exact (Measure.absolutelyContinuous_smul (by simp [hl.ne'])).ae_le h1

theorem preimage_ball (x : Plane) {l : ℝ} (hl : 0 < l) (R : ℝ) :
    (fun y : Plane => x + l • y) ⁻¹' ball x (l * R) = ball 0 R := by
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hl.le, sub_zero]
  exact mul_lt_mul_iff_right₀ hl

theorem preimage_annulus (x : Plane) {l : ℝ} (hl : 0 < l) (R R' : ℝ) :
    (fun y : Plane => x + l • y) ⁻¹' annulus x (l * R) (l * R') = annulus 0 R R' := by
  ext y
  simp only [annulus, mem_preimage, mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hl.le, sub_zero]
  exact and_congr (mul_lt_mul_iff_right₀ hl) (mul_lt_mul_iff_right₀ hl)

/-- The square of side `8s` in a good square. -/
theorem IsGaugedSquare.eighth {η : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ} {σ r δ s S : ℝ}
    {x : Plane} (h : IsGaugedSquare η b ρ k e σ r δ x S) (h1 : S / 64 ≤ s) (h2 : s ≤ S / 16) :
    ∃ δ', δ' ≤ 8 * δ ∧ IsGaugedSquare η b ρ k e σ r δ' x (8 * s) := by
  have hS := h.side_pos
  have hs : 0 < s := by linarith
  have ht : 8 * s / S * S = 8 * s := div_mul_cancel₀ _ hS.ne'
  have ht0 : 1 / 8 ≤ 8 * s / S := by
    rw [le_div_iff₀ hS]
    linarith
  have h3 := Good.Smaller.proof η b ρ k e σ r δ x x S (8 * s / S) h
    ⟨by positivity, by rw [div_le_one hS]; linarith⟩ (by
      rw [ht]
      exact openSquare_mono x (by linarith))
  rw [ht] at h3
  refine ⟨_, ?_, h3⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [h.delta_pos]

/-! ### The mean exit time -/

/-- The limit `(1/4 - |y|²)/(4σ)` of the exit time in the disk of radius `1/2`. -/
noncomputable def exitLimit (σ : ℝ) (y : Plane) : ℝ := (1 / 4 - ‖y‖ ^ 2) / (4 * σ)

theorem gradient_exitLimit (σ : ℝ) (y : Plane) :
    ∇ (exitLimit σ) y = (-σ⁻¹) • ((1 / 2 : ℝ) • (y - 0)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub (1 / 4)).mul_const (4 * σ)⁻¹
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun z => by simp only [exitLimit, div_eq_mul_inv])
  ext v
  simp
  ring

theorem contDiff_exitLimit (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (exitLimit σ) := by
  unfold exitLimit
  exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _

theorem solvesDirichlet_exitLimit {σ : ℝ} (hσ : 0 < σ) :
    SolvesDirichlet (ball 0 (1 / 2)) σ 0 (fun _ => 1) 0 (exitLimit σ) := by
  have hUb : Bornology.IsBounded (ball (0 : Plane) (1 / 2)) := isBounded_ball
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Plane) (1 / 2))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
  have hc := (contDiff_exitLimit σ).continuous
  have hg : Continuous (∇ (exitLimit σ)) := by
    rw [show ∇ (exitLimit σ) = fun y => (-σ⁻¹) • ((1 / 2 : ℝ) • (y - 0)) from
      funext (gradient_exitLimit σ)]
    fun_prop
  have bdd : ∀ {E : Type} [NormedAddCommGroup E] (F : Plane → E), Continuous F →
      MemLp F 2 (volume.restrict (ball (0 : Plane) (1 / 2))) := by
    intro E _ F hF
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) (1 / 2)).exists_bound_of_continuousOn
      hF.continuousOn
    exact MemLp.of_bound (hF.continuousOn.aestronglyMeasurable measurableSet_ball) M
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => hM x (ball_subset_closedBall hx))
  have h1 : IsH1 (ball 0 (1 / 2)) (exitLimit σ) (∇ (exitLimit σ)) :=
    Bg.H1OfContDiff.proof _ isOpen_ball _
      ((contDiff_exitLimit σ).contDiffOn.of_le (by norm_cast)) (bdd _ hc) (bdd _ hg)
  have h2 := Bg.H10OfContinuous.proof _ isOpen_ball hUb _ _ h1 hc.continuousOn fun x hx => by
    rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hx
    rw [exitLimit, hx]
    norm_num
  refine ⟨_, _, h1, by simpa using h2, fun φ hφ => ?_⟩
  have h3 := integral_half_sub_inner isOpen_ball (ball_subset_openSquare le_rfl) 0 hφ
  simp only [gradient_exitLimit, real_inner_smul_left _ _ (-σ⁻¹), Pi.zero_apply, inner_zero_left,
    zero_mul, integral_zero, add_zero, one_mul]
  rw [integral_const_mul, h3]
  field_simp

theorem exitLimit_sub_le {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) {y y₀ : Plane} {κ : ℝ}
    (hy : ‖y‖ ≤ 1 / 2) (hy₀ : ‖y₀‖ ≤ 1 / 2) (h : |‖y‖ - ‖y₀‖| ≤ 3 * κ) :
    |exitLimit σ y - exitLimit σ y₀| ≤ 2 * κ := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have h0 : 0 ≤ κ := by linarith [(abs_nonneg _).trans h]
  have h1 : exitLimit σ y - exitLimit σ y₀ =
      -((‖y‖ - ‖y₀‖) * (‖y‖ + ‖y₀‖)) / (4 * σ) := by
    rw [exitLimit, exitLimit]
    ring
  rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * σ),
    abs_of_nonneg (by positivity : 0 ≤ ‖y‖ + ‖y₀‖), div_le_iff₀ (by positivity)]
  calc |‖y‖ - ‖y₀‖| * (‖y‖ + ‖y₀‖) ≤ 3 * κ * 1 := by
        gcongr
        linarith
    _ ≤ 2 * κ * (4 * σ) := by nlinarith [hσ.1]

theorem isH2_zero (U : Set Plane) : IsH2 U 0 0 0 where
  isH1 := IsH1.zero
  grad _ := IsH1.zero

/-- Proposition 8.8 (ii), §8.3, §8.3. -/
theorem Good.ExitTime.proof_of (hB : Good.Disk.Stmt) (hO : Good.OfGood.Stmt)
    (hG : Good.GaugePrimal.Stmt) (hDi : Good.Dilate.Stmt) (hD : Good.DirichletGauged.Stmt)
    (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) :
    Good.ExitTime.Stmt := by
  obtain ⟨CG, hCG, hO⟩ := hO
  obtain ⟨δ₁, hδ₁, H⟩ := exit_uniform hG hDi hD hI hT hF (U₀ := ball 0 (1 / 8))
    (hB 0 (1 / 2) (by norm_num)).1 (ball_subset_openSquare le_rfl) measurableSet_ball (m := 1)
    (by norm_num) (isH2_zero _) (G := exitLimit) (κ₀ := 1 / 16) (A := 2) (by norm_num)
    (by norm_num) (fun σ hσ => solvesDirichlet_exitLimit (by linarith [hσ.1]))
    (fun σ => (contDiff_exitLimit σ).continuous.continuousOn) (by
      intro y₀ hy₀ κ hκ hκ1
      rw [mem_ball_zero_iff] at hy₀
      have h1 : ∀ y ∈ openSquare y₀ (3 * κ), ‖y‖ < 1 / 2 := fun y hy => by
        have := (abs_le.1 (abs_norm_sub_norm_le_of_mem hy)).2
        linarith
      exact ⟨fun y hy => mem_ball_zero_iff.2 (h1 y hy), fun σ hσ y hy =>
        exitLimit_sub_le hσ (h1 y hy).le (by linarith) (abs_norm_sub_norm_le_of_mem hy)⟩)
    (ε := 1 / 64) (by norm_num)
  have hCG0 : 0 < CG := by linarith
  refine ⟨δ₁ / (8 * CG), 7 / 8, by positivity, by norm_num, ?_⟩
  intro η σ r δ b x S s hg hδ hs1 hs2 τ p hτ hs
  rw [le_div_iff₀ (by positivity)] at hδ
  obtain ⟨δ', hδ', hg'⟩ := (hO η σ r δ b x S hg).eighth hs1 hs2
  have hl := hg'.side_pos
  have hs0 : 0 < s := by linarith
  set l := 8 * s with hl'
  have h4 : ball x (4 * s) = ball x (l * (1 / 2)) := by rw [hl']; ring_nf
  have h5 : ball x s = ball x (l * (1 / 8)) := by rw [hl']; ring_nf
  have k1 := (hτ.comp_affine x hl.ne').const_smul (l ^ 2)⁻¹
  have k2 := hs.comp_affine x hl.ne' (l ^ 2)⁻¹
  rw [h4, preimage_ball x hl] at k1 k2
  have k3 : ((l ^ 2)⁻¹ • fun y => l • p (x + l • y)) = fun y => ((l ^ 2)⁻¹ * l) • p (x + l • y) :=
    funext fun y => by simp [smul_smul]
  have k4 : (fun _ : Plane => (l ^ 2)⁻¹ * l ^ 2 * (1 : ℝ)) = fun _ => 1 := by
    funext y
    field_simp
  rw [k3] at k1
  simp only [k4] at k2
  have key := H η b _ _ _ σ r δ' x l hg' (by nlinarith) _ _ _ k1.toIsH1
    (by
      simp only [Pi.zero_apply, sub_zero]
      exact k1) k2
  rw [h5]
  refine ae_of_ae_affine x hl ?_
  rw [preimage_ball x hl]
  filter_upwards [key, ae_restrict_mem measurableSet_ball] with y hy hyB
  rw [mem_ball_zero_iff] at hyB
  have hσ0 : 0 < σ := by linarith [hg'.sigma_mem.1]
  have h6 : 15 / 512 ≤ exitLimit σ y := by
    rw [exitLimit, le_div_iff₀ (by positivity)]
    nlinarith [hg'.sigma_mem.2, norm_nonneg y]
  have h7 := (abs_le.1 hy).1
  simp only [Pi.smul_apply, smul_eq_mul] at h7
  have h8 : 7 / 512 ≤ (l ^ 2)⁻¹ * τ (x + l • y) := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), hl'] at h8
  nlinarith

/-! ### The annulus -/

/-- `Δ log |y|² = 0` for `y ≠ 0`. -/
theorem laplacian_log_norm_sq (a c : ℝ) {y : Plane} (hy : y ≠ 0) :
    Δ (fun z : Plane => a + c * Real.log (‖z‖ ^ 2)) y = 0 := by
  set F : Plane → ℝ := fun z => a + c * Real.log (‖z‖ ^ 2) with hF
  have hn : ∀ z : Plane, z ≠ 0 → ‖z‖ ^ 2 ≠ 0 := fun z hz => by simpa using hz
  have h1 : ∀ z : Plane, z ≠ 0 →
      HasFDerivAt F (c • ((‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z))) z := fun z hz =>
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (hn z hz)).const_mul c).const_add a
  have hC : ContDiffAt ℝ 2 F y :=
    contDiffAt_const.add (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.log (hn y hy)))
  have hd : DifferentiableAt ℝ (fderiv ℝ F) y :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : ∀ i : Fin 2, fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) = c * (2 / ‖y‖ ^ 2 - 4 * y i ^ 2 / (‖y‖ ^ 2) ^ 2) := by
    intro i
    have e1 : fderiv ℝ (fun z => fderiv ℝ F z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) = fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e2 : (fun z => fderiv ℝ F z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
        fun z => c * ((‖z‖ ^ 2)⁻¹ * (2 * z i)) := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      rw [(h1 z hz).fderiv]
      simp [EuclideanSpace.inner_single_right]
    have e3 : HasFDerivAt (fun z : Plane => (‖z‖ ^ 2)⁻¹)
        ((-((‖y‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ y)) y :=
      (hasDerivAt_inv (hn y hy)).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have e4 : HasFDerivAt (fun z : Plane => 2 * z i)
        ((2 : ℝ) • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) y :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    have e5 : HasFDerivAt (fun z : Plane => c * ((‖z‖ ^ 2)⁻¹ * (2 * z i))) _ y :=
      (e3.mul e4).const_mul c
    rw [← e1, e2.fderiv_eq, e5.fderiv]
    simp [EuclideanSpace.inner_single_right]
    field_simp
    ring
  rw [Basic.laplacian_eq_sum, Fin.sum_univ_two, h2, h2]
  have h3 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h4 := hn y hy
  have h5 : c * (2 / ‖y‖ ^ 2 - 4 * y 0 ^ 2 / (‖y‖ ^ 2) ^ 2) +
      c * (2 / ‖y‖ ^ 2 - 4 * y 1 ^ 2 / (‖y‖ ^ 2) ^ 2) =
        c * (4 / ‖y‖ ^ 2 - 4 * (y 0 ^ 2 + y 1 ^ 2) / (‖y‖ ^ 2) ^ 2) := by ring
  rw [h5, ← h3]
  field_simp
  ring

/-- The limit `log(1/(4|y|))/log 4` in the annulus `{1/16 < |y| < 1/4}`. -/
noncomputable def ringLimit (y : Plane) : ℝ :=
  -1 + -(2 * Real.log 4)⁻¹ * Real.log (‖y‖ ^ 2)

theorem contDiffOn_ringLimit : ContDiffOn ℝ (⊤ : ℕ∞) ringLimit {0}ᶜ := by
  intro y hy
  have hn : ‖y‖ ^ 2 ≠ 0 := by simpa using hy
  exact (contDiffAt_const.add (contDiffAt_const.mul
    ((contDiff_norm_sq ℝ).contDiffAt.log hn))).contDiffWithinAt

theorem log_four_pos : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [Real.exp_one_lt_three]

theorem ringLimit_eq {y : Plane} {n : ℕ} (hy : ‖y‖ = (2 ^ n)⁻¹) : ringLimit y = n / 2 - 1 := by
  have h1 := log_four_pos
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [ringLimit, hy, inv_pow, Real.log_inv, ← pow_mul, Real.log_pow, h2]
  have h3 : Real.log 2 ≠ 0 := by
    intro h
    rw [h2, h] at h1
    norm_num at h1
  push_cast
  field_simp
  ring

theorem ringLimit_sub_le {y y₀ : Plane} {κ : ℝ} (hy : 1 / 16 ≤ ‖y‖) (hy₀ : 1 / 16 ≤ ‖y₀‖)
    (h : |‖y‖ - ‖y₀‖| ≤ 3 * κ) : |ringLimit y - ringLimit y₀| ≤ 48 * κ := by
  have h1 := log_four_pos
  have aux : ∀ u v : ℝ, 1 / 16 ≤ u → 1 / 16 ≤ v → |u - v| ≤ 3 * κ →
      Real.log u - Real.log v ≤ 48 * κ := by
    intro u v hu hv huv
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    rw [← Real.log_div hu0.ne' hv0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
    have h2 := (abs_le.1 huv).2
    have h3 := (abs_nonneg _).trans huv
    nlinarith
  have h2 : |Real.log ‖y‖ - Real.log ‖y₀‖| ≤ 48 * κ := by
    refine abs_le.2 ⟨?_, aux _ _ hy hy₀ h⟩
    have := aux _ _ hy₀ hy (by rwa [abs_sub_comm])
    linarith
  have h3 : ringLimit y - ringLimit y₀ =
      -((Real.log 4)⁻¹ * (Real.log ‖y‖ - Real.log ‖y₀‖)) := by
    rw [ringLimit, ringLimit, Real.log_pow, Real.log_pow]
    field_simp
    push_cast
    ring
  rw [h3, abs_neg, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h1)).trans h2

theorem closure_annulus_subset (R R' : ℝ) :
    closure (annulus (0 : Plane) R R') ⊆ {y | R ≤ ‖y‖ ∧ ‖y‖ ≤ R'} := by
  refine closure_minimal (fun y hy => ?_) ?_
  · rw [annulus, mem_ofPred_eq, dist_zero_right] at hy
    exact ⟨hy.1.le, hy.2.le⟩
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

theorem norm_eq_of_mem_frontier {R R' : ℝ} {y : Plane}
    (hy : y ∈ frontier (annulus (0 : Plane) R R')) : ‖y‖ = R ∨ ‖y‖ = R' := by
  rw [(isOpen_annulus 0 R R').frontier_eq] at hy
  obtain ⟨h1, h2⟩ := closure_annulus_subset R R' hy.1
  by_contra! h
  refine hy.2 ?_
  rw [annulus, mem_ofPred_eq, dist_zero_right]
  exact ⟨h1.lt_of_ne' h.1, h2.lt_of_ne h.2⟩

/-- A smooth function which vanishes on both circles. -/
theorem isH10_of_test_sub {V : Set Plane} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {φ ψ : Plane → ℝ} (hφ : IsTest univ φ) (hψ : IsTest univ ψ)
    (h : ∀ x ∈ frontier V, φ x = ψ x) : IsH10 V (fun x => φ x - ψ x) (∇ φ - ∇ ψ) := by
  refine Bg.H10OfContinuous.proof V hV hVb _ _ ?_ ?_ fun x hx => sub_eq_zero.2 (h x hx)
  · exact IsH1.mono hV (subset_univ V)
      ((hφ.isH1 univ subset_rfl).sub (hψ.isH1 univ subset_rfl))
  · exact (hφ.contDiff.continuous.sub hψ.contDiff.continuous).continuousOn

/-- Proposition 8.8 (iii), §8.3, §8.3. -/
theorem Good.ExitRing.proof_of (hB : Good.Disk.Stmt) (hO : Good.OfGood.Stmt)
    (hG : Good.GaugePrimal.Stmt) (hDi : Good.Dilate.Stmt) (hD : Good.DirichletGauged.Stmt)
    (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) :
    Good.ExitRing.Stmt := by
  obtain ⟨CG, hCG, hO⟩ := hO
  set U := annulus (0 : Plane) (1 / 16) (1 / 4) with hU
  have hUo : IsOpen U := isOpen_annulus 0 _ _
  have hUball : U ⊆ ball 0 (1 / 4) := fun y hy => hy.2
  have hUb : Bornology.IsBounded U := isBounded_ball.subset hUball
  have hU0 : closure U ⊆ {0}ᶜ := fun y hy h0 => by
    have := (closure_annulus_subset _ _ hy).1
    rw [mem_singleton_iff.1 h0, norm_zero] at this
    norm_num at this
  -- a fixed function with the boundary values
  let B : ContDiffBump (0 : Plane) := ⟨1 / 16, 1 / 5, by norm_num, by norm_num⟩
  have hBt : IsTest univ B := ⟨B.contDiff, B.hasCompactSupport, subset_univ _⟩
  have hB1 : ∀ y : Plane, ‖y‖ = 1 / 16 → B y = 1 := fun y hy =>
    B.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hy])
  have hB0 : ∀ y : Plane, ‖y‖ = 1 / 4 → B y = 0 := fun y hy =>
    B.zero_of_le_dist (by rw [dist_zero_right, hy]; norm_num)
  have hB2 : IsH2 U B (∇ B) fun i => ∇ fun x => ∇ B x i :=
    ⟨IsH1.mono hUo (subset_univ U) (hBt.isH1 univ subset_rfl), fun i => by
      simp only [Spaces.gradient_apply]
      exact IsH1.mono hUo (subset_univ U) ((Contraction.isTest_partial hBt i).isH1 univ subset_rfl)⟩
  have hGc : ContinuousOn ringLimit (closure U) := contDiffOn_ringLimit.continuousOn.mono hU0
  have hGs : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, SolvesDirichlet U σ 0 (fun _ => 0) B ringLimit := by
    intro σ _
    obtain ⟨g1, g2⟩ := weakSol_of_laplacian_eq_zero isOpen_compl_singleton hUo hUb hU0
      contDiffOn_ringLimit fun x hx => laplacian_log_norm_sq _ _ hx
    refine ⟨_, _, g1, Bg.H10OfContinuous.proof U hUo hUb _ _
      (g1.sub hB2.isH1) (hGc.sub hBt.contDiff.continuous.continuousOn) fun x hx => ?_,
      fun φ hφ => ?_⟩
    · rcases norm_eq_of_mem_frontier hx with h | h
      · rw [hB1 x h, ringLimit_eq (n := 4) (by rw [h]; norm_num)]
        norm_num
      · rw [hB0 x h, ringLimit_eq (n := 2) (by rw [h]; norm_num)]
        norm_num
    · have g3 := Contraction.weakSol_iff.1 g2 φ hφ
      have g4 : ∀ x, flux (fun _ => 1) 0 (∇ ringLimit) x = ∇ ringLimit x := fun x => by simp [flux]
      simp only [g4] at g3
      rw [g3]
      simp
  have hUL : IsLipschitzDomain U := (hB 0 (1 / 4) (by norm_num)).2 _ (by norm_num) (by norm_num)
  obtain ⟨δ₁, hδ₁, H⟩ := exit_uniform hG hDi hD hI hT hF (U₀ := annulus 0 (3 / 32) (5 / 32))
    hUL (hUball.trans (ball_subset_openSquare (by norm_num)))
    (isOpen_annulus 0 _ _).measurableSet (m := 0) (by norm_num) hB2 (G := fun _ => ringLimit)
    (κ₀ := 1 / 96) (A := 48) (by norm_num) (by norm_num) hGs
    (fun _ => hGc.mono subset_closure) (by
      intro y₀ hy₀ κ hκ hκ1
      rw [annulus, mem_ofPred_eq, dist_zero_right] at hy₀
      have h1 : ∀ y ∈ openSquare y₀ (3 * κ), 1 / 16 < ‖y‖ ∧ ‖y‖ < 1 / 4 := fun y hy => by
        have := abs_le.1 (abs_norm_sub_norm_le_of_mem hy)
        constructor <;> linarith
      exact ⟨fun y hy => by simpa [hU, annulus] using h1 y hy, fun σ hσ y hy =>
        ringLimit_sub_le (h1 y hy).1.le (by linarith) (abs_norm_sub_norm_le_of_mem hy)⟩)
    (ε := 1 / 4) (by norm_num)
  have hCG0 : 0 < CG := by linarith
  refine ⟨δ₁ / (8 * CG), by positivity, ?_⟩
  intro η σ r δ b x S s hg hδ hs1 hs2 u h p q hh hh1 hu huh hs huc y hy
  rw [le_div_iff₀ (by positivity)] at hδ
  obtain ⟨δ', hδ', hg'⟩ := (hO η σ r δ b x S hg).eighth hs1 hs2
  have hl := hg'.side_pos
  have hs0 : 0 < s := by linarith
  set l := 8 * s with hl'
  have h4 : annulus x (s / 2) (2 * s) = annulus x (l * (1 / 16)) (l * (1 / 4)) := by
    rw [hl']
    ring_nf
  have h6 : ball x (2 * s) = ball x (l * (1 / 4)) := by rw [hl']; ring_nf
  rw [h4] at hu huh hs huc
  have k1 := hu.comp_affine x hl.ne'
  have k2 := hs.comp_affine x hl.ne' 1
  have k3 := huh.comp_affine x hl.ne'
  have k4 : IsTest univ fun y => h (x + l • y) := by
    have := Spaces.isTest_comp_affine (z := x) (h6 ▸ hh) hl.ne'
    exact ⟨this.contDiff, this.compact, subset_univ _⟩
  rw [preimage_annulus x hl] at k1 k2 k3
  have k5 := isH10_of_test_sub hUo hUb k4 hBt fun z hz => by
    have h7 : ‖(x + l • z) - x‖ = l * ‖z‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    rcases norm_eq_of_mem_frontier hz with h | h
    · rw [hB1 z h]
      refine hh1 _ ?_
      rw [mem_closedBall, dist_eq_norm, h7, h, hl']
      linarith
    · rw [hB0 z h]
      refine image_eq_zero_of_notMem_tsupport fun h8 => ?_
      have h9 := hh.support h8
      rw [mem_ball, dist_eq_norm, h7, h, hl'] at h9
      linarith
  have k6 := (k3.add k5).congr_ae (u' := fun y => u (x + l • y) - B y)
    (ae_of_all _ fun y => by simp) Filter.EventuallyEq.rfl
  have key := H η b _ _ _ σ r δ' x l hg' (by nlinarith) (fun y => u (x + l • y)) _ _ k1 k6
    (by simpa [hU] using k2)
  -- the point `y`
  set U₀ := annulus (0 : Plane) (3 / 32) (5 / 32) with hU₀
  have hU₀U : U₀ ⊆ U := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hc : ContinuousOn (fun y => u (x + l • y)) U := by
    refine huc.comp (by fun_prop) fun z hz => ?_
    rw [hU, ← preimage_annulus x hl] at hz
    exact hz
  have hfin := nonneg_of_ae_nonneg (isOpen_annulus 0 _ _)
    (((hc.mono hU₀U).sub (hGc.mono (hU₀U.trans subset_closure))).add
      (continuousOn_const (c := 1 / 4)))
    (key.mono fun z hz => by
      have := (abs_le.1 hz).1
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith)
  have hyn : ‖l⁻¹ • (y - x)‖ = 1 / 8 := by
    rw [norm_smul, ← dist_eq_norm, hy, norm_inv, Real.norm_of_nonneg hl.le, hl']
    field_simp
  have h8 := hfin (l⁻¹ • (y - x)) (by
    rw [annulus, mem_ofPred_eq, dist_zero_right, hyn]
    norm_num)
  simp only [Pi.add_apply, Pi.sub_apply, smul_inv_smul₀ hl.ne', add_sub_cancel] at h8
  rw [ringLimit_eq (n := 3) (by rw [hyn]; norm_num)] at h8
  norm_num at h8
  linarith

end PlanarDrift
