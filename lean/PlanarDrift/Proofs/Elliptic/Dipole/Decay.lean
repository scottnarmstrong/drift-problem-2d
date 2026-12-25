module

public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
import PlanarDrift.Proofs.Bg.Harmonic.PeriodicPoisson

/-! For `BC.Dipole` (§7.9). The average of a bounded periodic function `f` with mean zero,
dilated by `s`, against a fixed smooth function with exponential decay is at most `C / (1 + s⁴)`.
There is no Fourier series: `f = Δ²N` with a bounded periodic `N` by two applications of
`Bg.PeriodicPoisson`, and one integrates by parts four times. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Dipole

open Kernels

/-- Change of variables `w = y + s u`. -/
theorem integral_dilate (F : Plane → ℝ) (y : Plane) {s : ℝ} (hs : 0 < s) :
    ∫ u, F (y + s • u) = (s ^ 2)⁻¹ * ∫ w, F w := by
  have h := Measure.integral_comp_smul (volume : Measure Plane) (fun w => F (y + w)) s
  rw [h, integral_add_left_eq_self F y, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity)]

private theorem contDiff_dilate (y : Plane) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun w : Plane => s⁻¹ • (w - y) := by fun_prop

private theorem isTest_dilate {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (y : Plane) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => ψ (s⁻¹ • (w - y))) ∧
      HasCompactSupport fun w => ψ (s⁻¹ • (w - y)) := by
  refine ⟨h.comp (contDiff_dilate y s), ?_⟩
  exact hc.comp_homeomorph ((Homeomorph.subRight y).trans
    (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')))

private theorem pd_dilate {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (y : Plane) (s : ℝ)
    (i : Fin 2) (w : Plane) :
    pd i (fun w => ψ (s⁻¹ • (w - y))) w = s⁻¹ * pd i ψ (s⁻¹ • (w - y)) := by
  have h1 : HasFDerivAt (fun w : Plane => s⁻¹ • (w - y)) (s⁻¹ • ContinuousLinearMap.id ℝ Plane) w :=
    ((hasFDerivAt_id w).sub_const y).const_smul s⁻¹
  have h2 := (h.differentiable (by simp) (s⁻¹ • (w - y))).hasFDerivAt.comp w h1
  unfold pd
  rw [show (fun w => ψ (s⁻¹ • (w - y))) = ψ ∘ fun w => s⁻¹ • (w - y) from rfl, h2.fderiv]
  simp

private theorem lap_dilate {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (y : Plane) (s : ℝ)
    (w : Plane) :
    lap (fun w => ψ (s⁻¹ • (w - y))) w = (s ^ 2)⁻¹ * lap ψ (s⁻¹ • (w - y)) := by
  have e (i : Fin 2) : pd i (pd i fun w => ψ (s⁻¹ • (w - y))) w =
      (s ^ 2)⁻¹ * pd i (pd i ψ) (s⁻¹ • (w - y)) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun w => pd i ψ (s⁻¹ • (w - y)) :=
      (contDiff_pd h i).comp (contDiff_dilate y s)
    rw [funext (pd_dilate h y s i), pd_const_mul hc, pd_dilate (contDiff_pd h i)]
    ring
  simp only [lap, e]
  ring

/-- The equation `f = ΔM`, dilated, tested with a smooth function with exponential decay. -/
private theorem dilate_weak {f M : Plane → ℝ} {A B : ℝ} (hf : Measurable f) (hfA : ∀ x, |f x| ≤ A)
    (hM : ContDiff ℝ 1 M) (hMB : ∀ x, |M x| ≤ B)
    (hw : ∀ φ, IsTest univ φ → ∫ x, ⟪∇ M x, ∇ φ x⟫ = -∫ x, f x * φ x) {k : Plane → ℝ}
    (hk : UDecay 1 fun _ : Unit => k) (y : Plane) {s : ℝ} (hs : 0 < s) :
    ∫ u, f (y + s • u) * k u = (s ^ 2)⁻¹ * ∫ u, M (y + s • u) * lap k u := by
  have hsu : Continuous fun u : Plane => y + s • u := by fun_prop
  have test {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
      ∫ u, f (y + s • u) * ψ u = (s ^ 2)⁻¹ * ∫ u, M (y + s • u) * lap ψ u := by
    obtain ⟨t1, t2⟩ := isTest_dilate h hc y hs
    have ht : IsTest univ fun w => ψ (s⁻¹ • (w - y)) := ⟨t1, t2, subset_univ _⟩
    have h1 := (integral_inner_gradient_test hM ht).symm.trans (hw _ ht)
    simp only [laplacian_eq_lap t1, lap_dilate h y s] at h1
    have e (u : Plane) : s⁻¹ • (y + s • u - y) = u := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
    have h2 := integral_dilate (fun w => f w * ψ (s⁻¹ • (w - y))) y hs
    have h3 := integral_dilate (fun w => M w * ((s ^ 2)⁻¹ * lap ψ (s⁻¹ • (w - y)))) y hs
    simp only [e] at h2 h3
    rw [h2, ← neg_inj.1 h1, ← h3, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u => by ring)
  obtain ⟨φ, c1, c2, c3⟩ := exists_approx hk
  have b (g : Plane → ℝ) (D : ℝ) (hg : ∀ x, |g x| ≤ D) :
      ∀ᵐ u : Plane, |g (y + s • u)| ≤ D * Real.exp (0 * ‖u‖) :=
    .of_forall fun u => by simpa using hg _
  have l1 := (tendsto_integral_mul one_pos (hf.comp hsu.measurable).aestronglyMeasurable
    (b f A hfA) c2 c3).2
  have l2 := (tendsto_integral_mul one_pos (hM.continuous.comp hsu).aestronglyMeasurable
    (b M B hMB) c2.lap c3.lap).2
  refine tendsto_nhds_unique l1 ((l2.const_mul (s ^ 2)⁻¹).congr fun n => ?_)
  exact (test (c2.contDiff n) (c1 n)).symm

/-- Smooth functions with exponential decay are integrable. -/
theorem integrable_of_decay {k : Plane → ℝ} (hk : UDecay 1 fun _ : Unit => k) :
    Integrable k := by
  obtain ⟨φ, _, c2, c3⟩ := exists_approx hk
  have h := (tendsto_integral_mul (u := fun _ => 1) (B := 1) (g := 0) one_pos
    aestronglyMeasurable_const (.of_forall fun x => by simp) (φ := fun _ => k) (f := k)
    ⟨fun _ => hk.contDiff (), fun n => let ⟨M, h0, h⟩ := hk.bound n; ⟨M, h0, fun _ => h ()⟩⟩
    fun x => .of_forall fun _ => .rfl).1 0
  simpa using h

private theorem abs_integral_mul_le {g k : Plane → ℝ} {D : ℝ} (hg : ∀ x, |g x| ≤ D)
    (hk : Integrable k) : |∫ u, g u * k u| ≤ D * ∫ u, |k u| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hk.abs.const_mul D) (.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg u) (abs_nonneg _)

/-- A dilated periodic function with mean zero against a smooth function with exponential decay. -/
theorem exists_dilate_le {k : Plane → ℝ} (hk : UDecay 1 fun _ : Unit => k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x (n : Fin 2 → ℤ), f (x + latticePoint n) = f x) → ∫ x in unitCell, f x = 0 →
      ∀ (y : Plane) (s : ℝ), 0 < s → |∫ u, f (y + s • u) * k u| ≤ C * (1 + s ^ 4)⁻¹ := by
  obtain ⟨C, hP⟩ := Bg.PeriodicPoisson.proof
  have i1 := integrable_of_decay hk
  have i2 := integrable_of_decay hk.lap.lap
  set I := ∫ u, |k u|
  set J := ∫ u, |lap (lap k) u|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  refine ⟨I + |C * (2 * (C * 1))| * J, by positivity, fun f hf hf1 hfp hf0 y s hs => ?_⟩
  obtain ⟨M, hM, hMp, hMb, hMw⟩ := hP f 1 hf hf1 hfp hf0
  set a := ∫ x in unitCell, M x with ha
  have hvol := BgMean.volume_real_unitCell
  have hcell : volume unitCell ≠ ⊤ := fun h => by simp [measureReal_def, h] at hvol
  have hMi : IntegrableOn M unitCell := BgMean.integrableOn_unitCell hM.continuous.locallyIntegrable
  have haC : |a| ≤ C * 1 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unitCell) (f := M)
      (C := C * 1) hcell.lt_top fun x _ => (hMb x).1
    rwa [hvol, mul_one] at h
  set M' : Plane → ℝ := fun x => M x - a with hM'
  have hM1 : ContDiff ℝ 1 M' := hM.sub contDiff_const
  have hMb' (x : Plane) : |M' x| ≤ 2 * (C * 1) :=
    (abs_sub _ _).trans (by linarith [(hMb x).1])
  have hgr (x : Plane) : ∇ M' x = ∇ M x := by
    simp only [gradient, hM', fderiv_sub_const]
  obtain ⟨N, hN, _, hNb, hNw⟩ := hP M' (2 * (C * 1)) hM1.continuous.measurable hMb'
    (fun x n => by simp only [hM', hMp]) (by
      rw [integral_sub hMi (integrableOn_const hcell), setIntegral_const, hvol, one_smul, ← ha,
        sub_self])
  have e1 := dilate_weak hf hf1 hM1 hMb' (fun φ hφ => by simp only [hgr]; exact hMw φ hφ) hk y hs
  have e2 := dilate_weak hM1.continuous.measurable hMb' hN (fun x => (hNb x).1) hNw hk.lap y hs
  have b1 : |∫ u, f (y + s • u) * k u| ≤ 1 * I := abs_integral_mul_le (fun u => hf1 _) i1
  have b2 : |∫ u, N (y + s • u) * lap (lap k) u| ≤ |C * (2 * (C * 1))| * J :=
    abs_integral_mul_le (fun u => (hNb _).1.trans (le_abs_self _)) i2
  have b3 : s ^ 4 * |∫ u, f (y + s • u) * k u| ≤ |C * (2 * (C * 1))| * J := by
    refine le_trans (le_of_eq ?_) b2
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹)]
    field_simp
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

end PlanarDrift.Dipole
