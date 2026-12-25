module

public import PlanarDrift.Proofs.Bg.Spaces.Affine
public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Good.Gauge

/-! Target `Good.Dilate` (`x.s8.unit`, §6.1, §8.1): a gauged square in other units of
length, from the invariance of the excess, `CG.Affine`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces

/-- The similarity `y ↦ a + S y` does not produce null sets. -/
theorem quasiMeasurePreserving_affine (a : Plane) {S : ℝ} (hS : S ≠ 0) (U : Set Plane) :
    Measure.QuasiMeasurePreserving (fun y : Plane => a + S • y)
      (volume.restrict ((fun y : Plane => a + S • y) ⁻¹' U)) (volume.restrict U) where
  measurable := (measurableEmbedding_affine a hS).measurable
  absolutelyContinuous := by
    rw [map_affine_restrict a hS U]
    exact Measure.smul_absolutelyContinuous

/-- A local gauge in units of the length `S`, with the origin at `a`. -/
theorem isLocalGauge_rescale {U : Set Plane} (hU : IsOpen U) {r η : ℝ} {b e : Plane → Plane}
    {ρ k : Plane → ℝ} (h : IsLocalGauge U r (fun y => η • b y) ρ k e) (a : Plane) {S : ℝ}
    (hS : 0 < S) :
    IsLocalGauge ((fun y : Plane => a + S • y) ⁻¹' U) (r / S)
      (fun y => (S * η) • rescale a S b y) (rescale a S ρ) (rescale a S k)
      (rescale a S fun x => S • e x) := by
  have hq := quasiMeasurePreserving_affine a hS.ne' U
  have hder : ∀ x ∈ (fun y : Plane => a + S • y) ⁻¹' U, ∀ v : Plane,
      fderiv ℝ (rescale a S fun x => S • e x) x v = (S ^ 2) • fderiv ℝ e (a + S • x) v := by
    intro x hx v
    have h1 : HasFDerivAt e (fderiv ℝ e (a + S • x)) (a + S • x) :=
      ((h.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Plane => a + S • y) (S • ContinuousLinearMap.id ℝ Plane) x :=
      ((hasFDerivAt_id x).const_smul S).const_add a
    have h3 : HasFDerivAt (rescale a S fun x => S • e x) _ x := (h1.comp x h2).const_smul S
    rw [h3.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two]
  constructor
  · refine ⟨h.isCoeff.aestronglyMeasurable_rho.comp_quasiMeasurePreserving hq,
      h.isCoeff.aestronglyMeasurable_k.comp_quasiMeasurePreserving hq, ?_⟩
    obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
    exact ⟨M, hM, hq.ae hb⟩
  · have h1 : ContDiffOn ℝ 1 (fun y => e (a + S • y)) ((fun y : Plane => a + S • y) ⁻¹' U) :=
      h.contDiffOn.comp (by fun_prop) fun _ hx => hx
    exact h1.const_smul S
  · intro x hx
    have h1 := h.divergence_eq _ hx
    simp only [divergence, hder x hx, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    rw [rescale, ← h1]
    field_simp
  · intro x hx
    have h1 := h.curl_eq _ hx
    simp only [curl, hder x hx, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    rw [rescale, ← h1]
    field_simp
  · obtain ⟨p, q, hp, hk, hc⟩ := h.current
    refine ⟨_, _, hp.comp_affine a hS.ne', hk.comp_affine a hS.ne', ?_⟩
    filter_upwards [hq.ae hc] with x hx
    have h1 : rescale a S ρ x • (S * η) • rescale a S b x =
        S • (ρ (a + S • x) • η • b (a + S • x)) := by
      simp only [rescale, smul_smul]
      congr 1
      ring
    rw [h1, hx, rot_smul, smul_sub, smul_sub]
    rfl

theorem mem_square_rescale (a z x : Plane) {S : ℝ} (hS : 0 < S) (l : ℝ) :
    a + S • x ∈ openSquare z l ↔ x ∈ openSquare (S⁻¹ • (z - a)) (l / S) := by
  refine forall_congr' fun i => ?_
  have h : (a + S • x) i - z i = S * (x i - (S⁻¹ • (z - a)) i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [h, abs_mul, abs_of_pos hS, ← lt_div_iff₀' hS]
  ring_nf

theorem preimage_square_rescale (a z : Plane) {S : ℝ} (hS : 0 < S) (l : ℝ) :
    (fun y : Plane => a + S • y) ⁻¹' openSquare z l = openSquare (S⁻¹ • (z - a)) (l / S) :=
  Set.ext fun x => mem_square_rescale a z x hS l

/-- The Hölder norm of the residual in other units. -/
theorem holderNorm_rescale (a z : Plane) {S l : ℝ} (hS : 0 < S) (hl : 0 < l) (α : ℝ)
    (e : Plane → Plane) :
    holderNorm α (S⁻¹ • (z - a)) (l / S) (rescale a S fun x => S • e x) =
      ENNReal.ofReal S * holderNorm α z l e := by
  have h1 : (fun x : Plane => rescale a S (fun x => S • e x) (S⁻¹ • (z - a) + (l / S) • x)) =
      fun x => S • e (z + l • x) := by
    funext x
    have h2 : a + S • (S⁻¹ • (z - a) + (l / S) • x) = z + l • x := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hS.ne', mul_div_cancel₀ _ hS.ne']
      module
    simp only [rescale, h2]
  rw [Norms.holderNorm_eq (div_pos hl hS), h1, Norms.holderNorm_eq hl]
  have hSe : ‖S‖ₑ = ENNReal.ofReal S := Real.enorm_of_nonneg hS.le
  simp only [holderNorm, ← smul_sub, enorm_smul, hSe, mul_add, ENNReal.mul_iSup, mul_div_assoc]
  simp only [mul_left_comm (ENNReal.ofReal (1 ^ α))]

end GoodExit

open GoodExit in
/-- `x.s8.unit`: a gauged square in other units, §6.1, §8.1. -/
theorem Good.Dilate.proof_of (hA : CG.Affine.Stmt) : Good.Dilate.Stmt := by
  intro η b ρ k e σ r δ z l a S hS h
  have hl := h.side_pos
  have hpre := preimage_square_rescale a z hS l
  refine ⟨mul_pos hS h.eta_pos, h.measurable.comp (measurable_const.add (measurable_const_smul S)),
    fun x => h.norm_le _, div_pos h.length_pos hS, div_pos hl hS, h.sigma_mem, h.delta_pos,
    ?_, ?_, fun y t ht hy => ?_⟩
  · rw [← hpre]
    exact isLocalGauge_rescale (Spaces.isOpen_openSquare z l) h.gauge a hS
  · rw [holderNorm_rescale a z hS hl, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine (le_of_eq ?_).trans h.residual
    congr 2
    field_simp
  · rw [(hA a y S t σ ρ k hS ht).2.2]
    have h1 := h.excess (a + S • y) (S * t) (mul_pos hS ht) fun x hx => by
      have hx' : a + S • (S⁻¹ • (x - a)) = x := by
        rw [smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
        abel
      rw [← hx'] at hx ⊢
      rw [mem_square_rescale a z _ hS]
      exact hy ((Norms.mem_openSquare_aff hS _).1 hx)
    rwa [div_div]

end PlanarDrift
