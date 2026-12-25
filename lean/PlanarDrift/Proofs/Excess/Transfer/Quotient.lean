module

public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Proofs.Closing.Background

/-! `Excess.GaugeQuotient`: (12.12) and (12.13), §12.3, for two local gauges of one drift.
-/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open Norms Spaces

private lemma two_algebra {χ ρ ρ' k' : ℝ} {e e' p p' q q' dχ dκ b : Plane} (hρ : ρ' ≠ 0)
    (hχ : χ = ρ / ρ') (h : ρ • b = e - p - rot q) (h' : ρ' • b = e' - p' - rot q')
    (hd : dχ = (ρ')⁻¹ • p - (ρ / ρ' ^ 2) • p') (hk : dκ = q - (χ • q' + k' • dχ)) :
    e = (ρ' • dχ - (-k') • rot dχ) + χ • e' + rot dκ := by
  have h1 : ρ • b = χ • (ρ' • b) := by rw [smul_smul, hχ, div_mul_cancel₀ _ hρ]
  rw [h, h'] at h1
  have h2 : ρ' • dχ = p - χ • p' := by
    rw [hd, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul, hχ]
    congr 2; field_simp
  rw [h2, hk]
  simp only [rot_sub, rot_add, rot_smul]
  have h3 : e = χ • (e' - p' - rot q') + p + rot q := by rw [← h1]; abel
  rw [h3]
  simp only [smul_sub, neg_smul]
  abel

/-- (12.12) and (12.13) for two local gauges of one drift. -/
theorem Excess.GaugeQuotient.proof : Excess.GaugeQuotient.Stmt := by
  intro z l r s hl β e e' ρ k ρ' k' h h'
  set U := openSquare z l with hUdef
  have hU : IsOpen U := Norms.isOpen_openSquare z l
  obtain ⟨p, q, hp, hq, hc⟩ := h.current
  obtain ⟨p', q', hp', hq', hc'⟩ := h'.current
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  obtain ⟨M', hM', hb'⟩ := h'.isCoeff.bounds
  have mρ := h.isCoeff.aestronglyMeasurable_rho
  have mρ' := h'.isCoeff.aestronglyMeasurable_rho
  have bρ : ∀ᵐ x ∂volume.restrict U, |ρ x| ≤ M := hb.mono fun x hx =>
    abs_le.2 ⟨by linarith [inv_pos.2 hM, hx.1], hx.2.1⟩
  have hχ : IsH1 U (fun x => ρ x / ρ' x) (fun x => (ρ' x)⁻¹ • p x - (ρ x / ρ' x ^ 2) • p' x) :=
    (Bg.H1Div.proof U hU ρ ρ' p p' M'⁻¹ (inv_pos.2 hM') hp' (hb'.mono fun x hx => hx.1)
      (memLp_mul_of_bound mρ bρ hp'.gradMemLp)).1 hp
  set Dχ : Plane → Plane := fun x => (ρ' x)⁻¹ • p x - (ρ x / ρ' x ^ 2) • p' x with hDχ
  have bχ : ∀ᵐ x ∂volume.restrict U, |ρ x / ρ' x| ≤ M * M' := by
    filter_upwards [bρ, hb'] with x h1 h2
    have h3 : 0 < ρ' x := (inv_pos.2 hM').trans_le h2.1
    rw [abs_div, abs_of_pos h3, div_eq_mul_inv]
    exact mul_le_mul h1 ((inv_le_comm₀ hM' h3).1 h2.1) (by positivity) hM.le
  have mχ := hχ.memLp.aestronglyMeasurable
  have hprod : IsH1 U (fun x => ρ x / ρ' x * k' x)
      (fun x => (ρ x / ρ' x) • q' x + k' x • Dχ x) :=
    (Bg.H1Mul.proof U hU _ k' _ q' hχ hq').2 (memLp_mul_of_bound mχ bχ hq'.memLp)
      ((memLp_mul_of_bound mχ bχ hq'.gradMemLp).add (memLp_mul_of_bound
        h'.isCoeff.aestronglyMeasurable_k (hb'.mono fun x hx => hx.2.2) hχ.gradMemLp))
  set Dκ : Plane → Plane := fun x => q x - ((ρ x / ρ' x) • q' x + k' x • Dχ x) with hDκ
  have hκ : IsH1 U (fun x => k x - ρ x / ρ' x * k' x) Dκ := hq.sub hprod
  have two : ∀ᵐ y ∂volume.restrict U,
      e y = flux ρ' (-k') Dχ y + (ρ y / ρ' y) • e' y + rot (Dκ y) := by
    filter_upwards [hc, hc', hb'] with y h1 h2 h3
    exact two_algebra ((inv_pos.2 hM').trans_le h3.1).ne' rfl h1 h2 rfl rfl
  refine ⟨Dχ, Dκ, hχ, hκ, two, fun φ hφ => ?_⟩
  have hskew : ∫ x in U, ⟪rot (Dκ x), ∇ φ x⟫ = 0 := IsH10.integral_inner_rot hκ hφ.isH10
  have hφ2 := hφ.memLp_gradient 2 (volume.restrict U)
  have i1 : Integrable (fun x => ⟪flux ρ' (-k') Dχ x, ∇ φ x⟫) (volume.restrict U) :=
    DirichletAux.integrable_inner (h'.isCoeff.neg.memLp_flux hχ.gradMemLp) hφ2
  have i2 : Integrable (fun x => ⟪rot (Dκ x), ∇ φ x⟫) (volume.restrict U) :=
    DirichletAux.integrable_inner (Norms.memLp_rot hκ.gradMemLp) hφ2
  have hsum := integral_add i1 i2
  rw [hskew, add_zero] at hsum
  rw [← hsum]
  refine integral_congr_ae (two.mono fun x hx => ?_)
  have e1 : (1 * (ρ x / ρ' x - 1)) • e' x + (e' x - e x) =
      -(flux ρ' (-k') Dχ x + rot (Dκ x)) := by
    rw [hx, one_mul, sub_smul, one_smul]; abel
  simp only [zero_mul, add_zero, zero_sub, e1, inner_neg_left, inner_add_left, neg_neg]

end PlanarDrift
