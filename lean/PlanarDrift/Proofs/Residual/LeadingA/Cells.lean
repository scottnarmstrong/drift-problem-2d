module

public import PlanarDrift.Proofs.Residual.LeadingA.Block
public import PlanarDrift.Proofs.Residual.LeadingA.Shift
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The variables `ξ̂_z` and `ξ̃_z` of §11.4: the test fields `ω_z p` are bounded in `C²`, the
covariances of the `ξ̂_z` are stationary by (P1), and they vanish for
`|z|_∞ > N` by (P2). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingLocal

variable {S : Scales} {ω : Plane → ℝ}

/-- The test fields `ω_z p` with `|p| = 1`. -/
lemma exists_isCkTest_cell (hω : IsLatticeProfile ω) : ∃ B : ℝ, 0 < B ∧ ∀ p : Plane, ‖p‖ = 1 →
    ∀ z : Fin 2 → ℤ, IsCkTest 2 1 (openSquare (latticePoint z) 4) B
      fun y => ω (y - latticePoint z) • p := by
  have h1 : ∀ j : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j ω y‖ ≤ B := fun j =>
    (hω.test.contDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hω.test.compact.iteratedFDeriv j)
  choose B hB using h1
  have hB0 : ∀ j, 0 ≤ B j := fun j => (norm_nonneg _).trans (hB j 0)
  refine ⟨1 + (B 0 + B 1 + B 2), by linarith [hB0 0, hB0 1, hB0 2], fun p hp z => ?_⟩
  have h2 : IsCkTest 2 1 (openSquare (latticePoint z + -latticePoint z) 4)
      (1 + (B 0 + B 1 + B 2)) fun y => ω y • p := by
    set L : ℝ →L[ℝ] Plane := ContinuousLinearMap.toSpanSingleton ℝ p
    have e : (fun y => ω y • p) = L ∘ ω := by
      funext y
      simp [L]
    have hL : ‖L‖ = 1 := by rw [ContinuousLinearMap.norm_toSpanSingleton, hp]
    have hc : ContDiff ℝ 2 ω := contDiff_infty.1 hω.test.contDiff 2
    refine ⟨hc.smul contDiff_const, hω.test.compact.smul_right, ?_, fun j hj y => ?_⟩
    · rw [add_neg_cancel]
      exact ((tsupport_smul_subset_left ω _).trans hω.test.support).trans
        (Hoelder.openSquare_mono 0 (by norm_num))
    · rw [one_pow, one_mul, e]
      refine (L.norm_iteratedFDeriv_comp_left hc.contDiffAt (by exact_mod_cast hj)).trans ?_
      rw [hL, one_mul]
      have h0 := hB0 0
      have h1 := hB0 1
      have h2 := hB0 2
      refine (hB j y).trans ?_
      interval_cases j <;> linarith
  simpa only [sub_eq_add_neg] using isCkTest_translate h2

/-- (P1): the variables `ξ̂_z` are the shifts of one variable. -/
lemma localCell_shift (hSh : Residual.LocalShift.Stmt) (hω : IsLatticeProfile ω)
    (hμ : IsDriftLaw S.μ S.Q) (hη : 0 < S.η) (hr : 0 < S.r₀) (hN : 4 ≤ S.N) (hδ : 0 ≤ S.δ)
    {p : Plane} (hp : ‖p‖ = 1) (z : Fin 2 → ℤ) :
    ∀ᵐ b ∂S.μ, S.localCell ω p z b =
      S.localCell ω p 0 (Drift.shift (S.r₀ • latticePoint z) b) := by
  obtain ⟨B, -, hB⟩ := exists_isCkTest_cell hω
  filter_upwards [hSh S hμ hη hr hN hδ z _ B (hB p hp z)] with b hb
  have e : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  simpa only [Scales.localCell, add_sub_cancel_right, e, sub_zero] using hb.1

private lemma cov_congr {μ : Measure Drift} {X X' Y Y' : Drift → ℝ} (h1 : X =ᵐ[μ] X')
    (h2 : Y =ᵐ[μ] Y') : cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae h1, integral_congr_ae h2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with b h3 h4
  rw [h3, h4]

/-- The covariances of the `ξ̂_z` depend on the difference only. -/
lemma cov_localCell_shift (hSh : Residual.LocalShift.Stmt) (hω : IsLatticeProfile ω)
    (hμ : IsDriftLaw S.μ S.Q) (hη : 0 < S.η) (hr : 0 < S.r₀) (hN : 4 ≤ S.N) (hδ : 0 ≤ S.δ)
    {p : Plane} (hp : ‖p‖ = 1) (hm : ∀ z, Measurable (S.localCell ω p z)) (z z' : Fin 2 → ℤ) :
    cov[S.localCell ω p z, S.localCell ω p z'; S.μ] =
      cov[S.localCell ω p 0, S.localCell ω p (z' - z); S.μ] := by
  have h := localCell_shift hSh hω hμ hη hr hN hδ hp
  have hT := measurePreserving_shift hμ S z
  have h1 : S.localCell ω p z' =ᵐ[S.μ]
      fun b => S.localCell ω p (z' - z) (Drift.shift (S.r₀ • latticePoint z) b) := by
    filter_upwards [h z', hT.quasiMeasurePreserving.ae (h (z' - z))] with b h2 h3
    have e : S.r₀ • latticePoint (z' - z) + S.r₀ • latticePoint z = S.r₀ • latticePoint z' := by
      rw [← smul_add]
      congr 1
      ext i
      simp [latticePoint]
    rw [h2, h3, shift_shift, e]
  rw [cov_congr (h z) h1]
  have h2 := covariance_map_fun (μ := S.μ) (Z := Drift.shift (S.r₀ • latticePoint z))
    (hm 0).aestronglyMeasurable (hm (z' - z)).aestronglyMeasurable hT.measurable.aemeasurable
  rw [← h2, hT.map_eq]

/-- The norm in `L²` of a bounded variable. -/
lemma eLpNorm_le_of_bound {μ : Measure Drift} [IsProbabilityMeasure μ] {X : Drift → ℝ}
    {M : ℝ} (hX : Measurable X) (h : ∀ b, |X b| ≤ M) : eLpNorm X 2 μ ≤ ENNReal.ofReal M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  refine (eLpNorm_mono_ae_real (g := fun _ => M) hX.aestronglyMeasurable (.of_forall h)).trans ?_
  rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
    Real.enorm_of_nonneg hM]

/-- A variable with a finite bound of its norm is in `L²`. -/
lemma memLp_of_eLpNorm_le {μ : Measure Drift} {X : Drift → ℝ} {M : ℝ}
    (h : eLpNorm X 2 μ ≤ ENNReal.ofReal M) : MemLp X 2 μ :=
  h.trans_lt ENNReal.ofReal_lt_top

/-- Halos at the distance `|z' - z|_∞ > N` have the distance at least `r₀ ≥ 1`. -/
lemma one_le_dist_halo (hr : 1 ≤ S.r₀) {z z' : Fin 2 → ℤ} (hw : z' - z ∉ box S.N) :
    ∀ x ∈ S.haloAt z, ∀ y ∈ S.haloAt z', 1 ≤ dist x y := by
  intro x hx y hy
  simp only [mem_box, not_forall, not_le, Pi.sub_apply] at hw
  obtain ⟨i, hi⟩ := hw
  have h3 : (S.N : ℝ) + 1 ≤ |(z' i : ℝ) - z i| := by exact_mod_cast Int.add_one_le_iff.2 hi
  have h4 := hx i
  have h5 := hy i
  have h6 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa using PiLp.norm_apply_le (x - y) i
  refine le_trans ?_ h6
  simp only [latticePoint, PiLp.smul_apply, smul_eq_mul] at h4 h5
  have h7 : S.r₀ * (S.N + 1) ≤ |S.r₀ * ((z' i : ℝ) - z i)| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    gcongr
  have h8 : |S.r₀ * ((z' i : ℝ) - z i)| ≤
      |x i - S.r₀ * (z i : ℝ)| + |x i - y i| + |y i - S.r₀ * (z' i : ℝ)| := by
    have e : S.r₀ * ((z' i : ℝ) - z i) =
      (x i - S.r₀ * (z i : ℝ)) - (x i - y i) - (y i - S.r₀ * (z' i : ℝ)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  nlinarith

/-- (P2) for two variables. -/
lemma cov_eq_zero (hμ : IsDriftLaw S.μ S.Q) (hr : 1 ≤ S.r₀) {X Y : Drift → ℝ} {z z' : Fin 2 → ℤ}
    (hX : Measurable[Drift.sigma (S.haloAt z)] X) (hY : Measurable[Drift.sigma (S.haloAt z')] Y)
    (hX2 : MemLp X 2 S.μ) (hY2 : MemLp Y 2 S.μ) (hw : z' - z ∉ box S.N) :
    cov[X, Y; S.μ] = 0 := by
  have hi := hμ.independent _ _ (Norms.isOpen_openSquare _ _) (Norms.isOpen_openSquare _ _)
    (one_le_dist_halo hr hw)
  have hf : IndepFun X Y S.μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hi hY.comap_le) hX.comap_le
  exact hf.covariance_eq_zero hX2 hY2

/-- (P2): the variables `ξ̂_0` and `ξ̂_w` are not correlated for `|w|_∞ > N`. -/
lemma cov_localCell_eq_zero (hμ : IsDriftLaw S.μ S.Q) (hr : 1 ≤ S.r₀) {p : Plane}
    (hs : ∀ z, Measurable[Drift.sigma (S.haloAt z)] (S.localCell ω p z))
    (h2 : ∀ z, MemLp (S.localCell ω p z) 2 S.μ) {w : Fin 2 → ℤ} (hw : w ∉ box S.N) :
    cov[S.localCell ω p 0, S.localCell ω p w; S.μ] = 0 :=
  cov_eq_zero hμ hr (hs 0) (hs w) (h2 0) (h2 w) (by rwa [sub_zero])

end PlanarDrift.LeadingLocal
