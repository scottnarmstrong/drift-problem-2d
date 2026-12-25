module

public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Parts
public import PlanarDrift.Proofs.Bg.Kernels.ResolventUnique

/-! `Gauge.Divergence` (Lemma 3.1 (ii), (3.3), §3.1). The bounded continuous function
`r²∇·𝐞 - (ρ-1)` solves `(1-r²Δ)u = 0` in the sense of distributions, by the adjoint equation of `ρ`
(`Gauge.Density`) and the equations of the components of `𝐞`; so it vanishes by
`Bg.ResolventUnique`. This is the cancellation of `1-r²Δ` in the paper. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace GaugeNorms

open Kernels

variable {φ : Plane → ℝ} {η r : ℝ} {b : Plane → Plane}

/-- The equation of the density in the sense of distributions:
`∫ ρ (φ - r²Δφ) = ∫ φ - r² ∫ ηρ b·∇φ`. -/
private lemma density_dist (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hρ : Continuous (density η b r)) {p : Plane → Plane} (hp : IsH1Loc univ (density η b r) p)
    (hs : IsWeakAdjointSol univ η b (r ^ 2)⁻¹ (fun _ => (r ^ 2)⁻¹) (density η b r) p)
    (hφ : IsTest univ φ) :
    ∫ x, density η b r x * (φ x - r ^ 2 * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x)) =
      (∫ x, φ x) - r ^ 2 * ((∫ x, η * density η b r x * b x 0 * pd 0 φ x) +
        ∫ x, η * density η b r x * b x 1 * pd 1 φ x) := by
  have h := hs φ hφ
  have i0 := integrable_mul_test hρ.locallyIntegrable hφ
  have ip := fun j => integrable_mul_test (locallyIntegrable_grad hp j) (isTest_pd hφ j)
  have ib := fun j => integrable_mul_test (locallyIntegrable_drift (η := η) hb hb1 hρ j)
    (isTest_pd hφ j)
  have id := fun j => integrable_mul_test hρ.locallyIntegrable (isTest_pd (isTest_pd hφ j) j)
  have ij := fun j => weakGrad_univ hp (isTest_pd hφ j) j
  have e1 : ∀ x, ⟪p x + (η * density η b r x) • b x, ∇ φ x⟫ + (r ^ 2)⁻¹ * density η b r x * φ x =
      (p x 0 * pd 0 φ x + p x 1 * pd 1 φ x) + (η * density η b r x * b x 0 * pd 0 φ x +
        η * density η b r x * b x 1 * pd 1 φ x) + (r ^ 2)⁻¹ * (density η b r x * φ x) :=
    fun x => by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply, pd, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  rw [setIntegral_univ, setIntegral_univ, integral_const_mul] at h
  simp only [e1] at h
  have h1 := (integral_add (((ip 0).add (ip 1)).add ((ib 0).add (ib 1)))
    (i0.const_mul (r ^ 2)⁻¹)).symm.trans h
  have h2 := integral_add ((ip 0).add (ip 1)) ((ib 0).add (ib 1))
  have h3 := integral_add (ip 0) (ip 1)
  have h4 := integral_add (ib 0) (ib 1)
  have e2 : ∀ x, density η b r x * (φ x - r ^ 2 * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x)) =
      density η b r x * φ x - r ^ 2 * (density η b r x * pd 0 (pd 0 φ) x +
        density η b r x * pd 1 (pd 1 φ) x) := fun x => by ring
  simp only [e2]
  have h5 := integral_sub i0 (((id 0).add (id 1)).const_mul (r ^ 2))
  have h6 := integral_add (id 0) (id 1)
  simp only [Pi.add_apply] at h1 h2 h3 h4 h5 h6
  rw [h2, h3, h4, integral_const_mul] at h1
  rw [h5, integral_const_mul, h6, ij 0, ij 1]
  field_simp at h1
  linarith

/-- `∫ ∂ᵢ𝐞ᵢ (φ - r²Δφ) = -∫ ηρ bᵢ ∂ᵢφ`. -/
private lemma residual_dist {v h : Plane → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin 2)
    (hw : ∀ φ, IsTest univ φ → (∫ x, v x * φ x) +
      r ^ 2 * ((∫ x, pd 0 v x * pd 0 φ x) + ∫ x, pd 1 v x * pd 1 φ x) = ∫ x, h x * φ x)
    (hφ : IsTest univ φ) :
    ∫ x, pd i v x * (φ x - r ^ 2 * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x)) =
      -∫ x, h x * pd i φ x := by
  have i0 := integrable_mul_test (continuous_pd hv i).locallyIntegrable hφ
  have id := fun j => integrable_mul_test (continuous_pd hv i).locallyIntegrable
    (isTest_pd (isTest_pd hφ j) j)
  have e2 : ∀ x, pd i v x * (φ x - r ^ 2 * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x)) =
      pd i v x * φ x - r ^ 2 * (pd i v x * pd 0 (pd 0 φ) x + pd i v x * pd 1 (pd 1 φ) x) :=
    fun x => by ring
  simp only [e2]
  have h5 := integral_sub i0 (((id 0).add (id 1)).const_mul (r ^ 2))
  have h6 := integral_add (id 0) (id 1)
  simp only [Pi.add_apply] at h5 h6
  have h7 := hw _ (isTest_pd hφ i)
  have h8 : ∀ j, ∫ x, pd i v x * pd j (pd j φ) x = ∫ x, pd j v x * pd j (pd i φ) x := fun j => by
    rw [parts_swap hv (isTest_pd hφ j) i j]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [pd_comm hφ.contDiff i j]
  rw [h5, integral_const_mul, h6, h8, h8, parts hv hφ, ← h7]
  ring

end GaugeNorms

open GaugeNorms Kernels in
/-- Lemma 3.1 (ii), (3.3): `r²∇·𝐞_r = ρ_r - 1` at every point. -/
theorem Gauge.Divergence.proof_of (hD : Gauge.Density.Stmt) : Gauge.Divergence.Stmt := by
  intro η r b hη hr hb hb1
  obtain ⟨C, hC1, H⟩ := hD (η * r)
  obtain ⟨hρ, hC, p, hp, hs⟩ := H η r b hη hr le_rfl hb hb1
  have hCi : (0 : ℝ) ≤ C⁻¹ := by positivity
  have hCa : ∀ y, |density η b r y| ≤ C := fun y =>
    abs_le.2 ⟨by linarith [(hC y).1], (hC y).2⟩
  have hw := fun i => residual_weak hη hr hb hb1 hρ hCa i
  have hc := fun i => (hw i).1
  have he : ContDiff ℝ 1 (residual η b r) := contDiff_euclidean.2 hc
  refine ⟨he, ?_⟩
  obtain ⟨M₀, hM₀⟩ := (hw 0).2.1
  obtain ⟨M₁, hM₁⟩ := (hw 1).2.1
  set u : Plane → ℝ := fun x => r ^ 2 * (pd 0 (fun x => residual η b r x 0) x +
    pd 1 (fun x => residual η b r x 1) x) - (density η b r x - 1) with hu
  have huc : Continuous u := (continuous_const.mul ((continuous_pd (hc 0) 0).add
    (continuous_pd (hc 1) 1))).sub (hρ.sub continuous_const)
  have hub : ∀ x, |u x| ≤ r ^ 2 * (M₀ + M₁) + (C + 1) := fun x => by
    have h0 := hM₀ 0 x
    have h1 := hM₁ 1 x
    have h2 := hCa x
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sub _ _).trans ?_))
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2)]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add h0 h1)
    · rw [abs_one]; gcongr
  have h0 := Bg.ResolventUnique.proof (r ^ 2) (r ^ 2 * (M₀ + M₁) + (C + 1)) u (by positivity)
    huc.aestronglyMeasurable (.of_forall fun x => (hub x).trans (le_mul_of_one_le_right
      ((abs_nonneg _).trans (hub x)) (Real.one_le_exp (by positivity)))) ?_
  · have h1 : u = 0 := (huc.ae_eq_iff_eq volume continuous_const).1 h0
    intro x
    have h2 := congrFun h1 x
    rw [hu] at h2
    simp only [Pi.zero_apply] at h2
    rw [divergence_eq hc]
    linarith
  · intro φ hφ
    simp only [laplacian_eq_lap hφ.contDiff, lap]
    set ψ : Plane → ℝ := fun x => φ x - r ^ 2 * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x) with hψ
    have hψt : IsTest univ ψ := by
      have h1 := (((isTest_pd (isTest_pd hφ 0) 0).add
        (isTest_pd (isTest_pd hφ 1) 1)).const_mul (-r ^ 2)).add hφ
      convert h1 using 1
      funext x; simp only [hψ, Pi.add_apply]; ring
    have i0 := integrable_mul_test (continuous_pd (hc 0) 0).locallyIntegrable hψt
    have i1 := integrable_mul_test (continuous_pd (hc 1) 1).locallyIntegrable hψt
    have i2 := integrable_mul_test hρ.locallyIntegrable hψt
    have i3 : Integrable ψ := hψt.continuous.integrable_of_hasCompactSupport hψt.compact
    have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ.compact
    have k : ∀ j, Integrable (pd j (pd j φ)) := fun j =>
      (isTest_pd (isTest_pd hφ j) j).continuous.integrable_of_hasCompactSupport
        (isTest_pd (isTest_pd hφ j) j).compact
    have hψI : ∫ x, ψ x = ∫ x, φ x := by
      have a1 := integral_sub iφ (((k 0).add (k 1)).const_mul (r ^ 2))
      have a2 := integral_add (k 0) (k 1)
      have a3 : ∀ j, ∫ x, pd j (pd j φ) x = 0 := fun j => (isTest_pd hφ j).integral_fderiv_apply _
      simp only [Pi.add_apply] at a1 a2
      rw [a1, integral_const_mul, a2, a3, a3]; ring
    have e : ∀ x, u x * ψ x = r ^ 2 * (pd 0 (fun x => residual η b r x 0) x * ψ x +
        pd 1 (fun x => residual η b r x 1) x * ψ x) - (density η b r x * ψ x - ψ x) :=
      fun x => by rw [hu]; ring
    have b1 := integral_sub ((i0.add i1).const_mul (r ^ 2)) (i2.sub i3)
    have b2 := integral_add i0 i1
    have b3 := integral_sub i2 i3
    simp only [Pi.add_apply, Pi.sub_apply] at b1 b2 b3
    change ∫ x, u x * ψ x = 0
    simp only [e]
    rw [b1, integral_const_mul, b2, b3, hψI, residual_dist (hc 0) 0 (hw 0).2.2 hφ,
      residual_dist (hc 1) 1 (hw 1).2.2 hφ, density_dist hr hb hb1 hρ hp hs hφ]
    ring

end PlanarDrift
