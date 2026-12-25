module

public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Divergence

/-! `Gauge.Current` ((3.4), §3.1): `ηρb = 𝐞 - ∇ρ - J∇k` almost everywhere. Tested with
`φ ∈ C_c^∞`: `(1-r²Δ)𝐞 = ηρb`, `Δ𝐞 = ∇(∇·𝐞) + J∇ curl 𝐞` after one integration by parts, and
`Gauge.Divergence`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open GaugeNorms Kernels in
/-- (3.4). -/
theorem Gauge.Current.proof_of (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) :
    Gauge.Current.Stmt := by
  intro η r b hη hr hb hb1
  obtain ⟨C, hC1, H⟩ := hD (η * r)
  obtain ⟨hρ, hC, p, hp, -⟩ := H η r b hη hr le_rfl hb hb1
  obtain ⟨C', H'⟩ := hR (η * r)
  obtain ⟨-, -, hk, -, q, hq⟩ := H' η r b hη hr le_rfl hb hb1
  refine ⟨p, q, fun z l _ => ⟨hp z l (subset_univ _), hq z l (subset_univ _)⟩, ?_⟩
  have hCi : (0 : ℝ) ≤ C⁻¹ := by positivity
  have hw := fun i => residual_weak hη hr hb hb1 hρ
    (fun y => abs_le.2 ⟨by linarith [(hC y).1], (hC y).2⟩) i
  have hc := fun i => (hw i).1
  have hdiv := fun x => (Gauge.Divergence.proof_of hD η r b hη hr hb hb1).2 x
  have hbl := locallyIntegrable_drift (η := η) hb hb1 hρ
  have hel := fun i => (hc i).continuous.locallyIntegrable (μ := volume)
  have hpl := locallyIntegrable_grad hp
  have hql := locallyIntegrable_grad hq
  -- the weak gradients of `ρ` and `k` in terms of the residual
  have hρt : ∀ φ, IsTest univ φ → ∀ i, ∫ x, p x i * φ x =
      -(r ^ 2 * ((∫ x, pd 0 (fun x => residual η b r x 0) x * pd i φ x) +
        ∫ x, pd 1 (fun x => residual η b r x 1) x * pd i φ x)) := fun φ hφ i => by
    have a0 := integrable_mul_test (continuous_pd (hc 0) 0).locallyIntegrable (isTest_pd hφ i)
    have a1 := integrable_mul_test (continuous_pd (hc 1) 1).locallyIntegrable (isTest_pd hφ i)
    have a2 : Integrable (pd i φ) := (isTest_pd hφ i).continuous.integrable_of_hasCompactSupport
      (isTest_pd hφ i).compact
    have e : ∀ x, density η b r x * pd i φ x = r ^ 2 *
        (pd 0 (fun x => residual η b r x 0) x * pd i φ x +
          pd 1 (fun x => residual η b r x 1) x * pd i φ x) + pd i φ x := fun x => by
      have h1 := hdiv x
      rw [divergence_eq hc] at h1
      linear_combination (-pd i φ x) * h1
    have b1 := integral_add ((a0.add a1).const_mul (r ^ 2)) a2
    have b2 := integral_add a0 a1
    have b3 : ∫ x, pd i φ x = 0 := hφ.integral_fderiv_apply _
    simp only [Pi.add_apply] at b1 b2
    rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero, ← weakGrad_univ hp hφ i]
    simp only [e]
    rw [b1, integral_const_mul, b2, b3, add_zero]
  have hkt : ∀ φ, IsTest univ φ → ∀ i, ∫ x, q x i * φ x =
      -(r ^ 2 * ((∫ x, pd 0 (fun x => residual η b r x 1) x * pd i φ x) -
        ∫ x, pd 1 (fun x => residual η b r x 0) x * pd i φ x)) := fun φ hφ i => by
    have a0 := integrable_mul_test (continuous_pd (hc 1) 0).locallyIntegrable (isTest_pd hφ i)
    have a1 := integrable_mul_test (continuous_pd (hc 0) 1).locallyIntegrable (isTest_pd hφ i)
    have e : ∀ x, stream η b r x * pd i φ x = r ^ 2 *
        (pd 0 (fun x => residual η b r x 1) x * pd i φ x -
          pd 1 (fun x => residual η b r x 0) x * pd i φ x) := fun x => by
      rw [stream, curl_eq hc]; ring
    rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero, ← weakGrad_univ hq hφ i]
    simp only [e]
    rw [integral_const_mul, integral_sub a0 a1]
  -- a component which vanishes against all test functions
  have key : ∀ f₁ f₂ f₃ f₄ : Plane → ℝ, LocallyIntegrable f₁ → LocallyIntegrable f₂ →
      LocallyIntegrable f₃ → LocallyIntegrable f₄ → (∀ φ, IsTest univ φ →
        (∫ x, f₁ x * φ x) - (∫ x, f₂ x * φ x) + (∫ x, f₃ x * φ x) + ∫ x, f₄ x * φ x = 0) →
      ∀ᵐ x, f₁ x - f₂ x + f₃ x + f₄ x = 0 := by
    intro f₁ f₂ f₃ f₄ h1 h2 h3 h4 h
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (((h1.sub h2).add h3).add h4)
      fun φ hφ hc => ?_
    have hφt : IsTest univ φ := ⟨hφ, hc, subset_univ _⟩
    have i1 := integrable_mul_test h1 hφt
    have i2 := integrable_mul_test h2 hφt
    have i3 := integrable_mul_test h3 hφt
    have i4 := integrable_mul_test h4 hφt
    have c1 := integral_add ((i1.sub i2).add i3) i4
    have c2 := integral_add (i1.sub i2) i3
    have c3 := integral_sub i1 i2
    simp only [Pi.add_apply, Pi.sub_apply] at c1 c2 c3
    rw [← h φ hφt, ← c3, ← c2, ← c1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  have h0 := key _ _ _ _ (hbl 0) (hel 0) (hpl 0) (hql 1).neg fun φ hφ => by
    simp only [Pi.neg_apply, neg_mul, integral_neg]
    rw [hρt φ hφ, hkt φ hφ, ← (hw 0).2.2 φ hφ, parts_swap (hc 1) hφ 0 1]
    ring
  have h1 := key _ _ _ _ (hbl 1) (hel 1) (hpl 1) (hql 0) fun φ hφ => by
    rw [hρt φ hφ, hkt φ hφ, ← (hw 1).2.2 φ hφ, parts_swap (hc 0) hφ 0 1]
    ring
  filter_upwards [h0, h1] with x h0 h1
  ext i
  fin_cases i
  · simp only [Pi.neg_apply] at h0
    simp [rot]
    linarith
  · simp [rot]
    linarith

end PlanarDrift
