module

public import PlanarDrift.Proofs.Elliptic.Coarse.Flux
public import PlanarDrift.Proofs.Elliptic.Coarse.Subadditive
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `TK.SquaresSum`, §6.2, proof §6.2: the inequality (3.11) in the parts,
the inequality of Cauchy and Schwarz for the sum, and the sharpness of the constant. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient
open PlanarDrift.Contraction (avgEnergy_nonneg avgEnergy_sq)

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {U V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l σ : ℝ}

/-- A solution of the homogeneous equation, restricted to a smaller open set. -/
lemma weakSol_mono (hU : MeasurableSet U) (hVU : V ⊆ U) {p : Plane → Plane}
    (h : IsWeakSol U ρ k 0 0 p) : IsWeakSol V ρ k 0 0 p := fun φ hφ => by
  have h1 := h φ (hφ.mono hVU)
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at h1 ⊢
  rw [← h1]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU fun x hx => by
    rw [hφ.gradient_eq_zero_of_notMem hx.2, inner_zero_right]).symm

/-- The inequality of Cauchy and Schwarz for series with weights. -/
lemma sq_tsum_le {ι : Type*} (κ a b : ι → ℝ≥0∞) :
    (∑' i, κ i * (a i * b i)) ^ 2 ≤ (∑' i, κ i * a i ^ 2) * ∑' i, κ i * b i ^ 2 := by
  have half : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  let _ : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun i => κ i ^ (1 / 2 : ℝ) * a i) (g := fun i => κ i ^ (1 / 2 : ℝ) * b i)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have e1 : ∀ i, κ i ^ (1 / 2 : ℝ) * a i * (κ i ^ (1 / 2 : ℝ) * b i) = κ i * (a i * b i) :=
    fun i => by
      rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
  have e2 : ∀ (c : ι → ℝ≥0∞) i, (κ i ^ (1 / 2 : ℝ) * c i) ^ (2 : ℝ) = κ i * c i ^ 2 :=
    fun c i => by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half, ENNReal.rpow_two]
  simp only [Pi.mul_apply, lintegral_count, e1, e2] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, half, half]

/-- The averages of a field over the parts of a partition, §6.2. -/
lemma enorm_average_le {ι : Type*} [Countable ι] (hl : 0 < l) {y : ι → Plane} {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hdis : Pairwise (Function.onFun Disjoint fun i => openSquare (y i) (t i)))
    (hcov : (⋃ i, openSquare (y i) (t i)) =ᵐ[volume] openSquare z l) {G : Plane → Plane}
    (hG : IntegrableOn G (openSquare z l)) :
    ‖⨍ x in openSquare z l, G x‖ₑ ≤
      ∑' i, ENNReal.ofReal ((t i / l) ^ 2) * ‖⨍ x in openSquare (y i) (t i), G x‖ₑ := by
  have hm : ∀ i, MeasurableSet (openSquare (y i) (t i)) := fun i =>
    (Norms.isOpen_openSquare _ _).measurableSet
  rw [setAverage_eq, ← setIntegral_congr_set hcov, integral_iUnion hm hdis
    (hG.congr_set_ae hcov), Hoelder.volume_real_openSquare z hl.le, enorm_smul]
  refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  have := (ht i).ne'
  rw [setAverage_eq, Hoelder.volume_real_openSquare _ (ht i).le, enorm_smul, ← mul_assoc,
    Real.enorm_of_nonneg (by positivity), Real.enorm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The energies of the parts of a partition. -/
lemma tsum_energy {ι : Type*} [Countable ι] (hl : 0 < l) {y : ι → Plane} {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hsub : ∀ i, openSquare (y i) (t i) ⊆ openSquare z l)
    (hdis : Pairwise (Function.onFun Disjoint fun i => openSquare (y i) (t i)))
    (hcov : (⋃ i, openSquare (y i) (t i)) =ᵐ[volume] openSquare z l)
    (hc : IsCoeff (openSquare z l) ρ k) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) :
    ∑' i, ENNReal.ofReal ((t i / l) ^ 2) *
      ENNReal.ofReal (avgEnergy (openSquare (y i) (t i)) ρ p) ^ 2 =
        ENNReal.ofReal (avgEnergy (openSquare z l) ρ p) ^ 2 := by
  have hm : ∀ i, MeasurableSet (openSquare (y i) (t i)) := fun i =>
    (Norms.isOpen_openSquare _ _).measurableSet
  have hi : IntegrableOn (fun x => ρ x * ‖p x‖ ^ 2) (openSquare z l) :=
    (DirichletAux.integrable_inner (hc.memLp_flux hp) hp).congr
      (.of_forall fun x => DirichletAux.inner_flux_self p x)
  have hs := (hasSum_integral_iUnion hm hdis (hi.congr_set_ae hcov)).mul_left (l ^ 2)⁻¹
  rw [setIntegral_congr_set hcov] at hs
  have hnn : ∀ i, 0 ≤ (l ^ 2)⁻¹ * ∫ x in openSquare (y i) (t i), ρ x * ‖p x‖ ^ 2 := fun i =>
    mul_nonneg (by positivity) (integral_nonneg_of_ae
      ((ae_pos (hc.mono (hsub i))).mono fun x hx => by
        simp only [Pi.zero_apply]; positivity))
  rw [← ENNReal.ofReal_pow (avgEnergy_nonneg _ _ _), avgEnergy_sq hc, setAverage_eq, smul_eq_mul,
    Hoelder.volume_real_openSquare z hl.le, ← hs.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  refine tsum_congr fun i => ?_
  have := (ht i).ne'
  rw [← ENNReal.ofReal_pow (avgEnergy_nonneg _ _ _), avgEnergy_sq (hc.mono (hsub i)),
    setAverage_eq, smul_eq_mul, Hoelder.volume_real_openSquare _ (ht i).le,
        ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf Norms Spaces

/-- Lemma 6.2 (ii), §6.2. -/
theorem TK.SquaresSum.proof : TK.SquaresSum.Stmt := by
  intro z l σ ρ k hl hσ hc ι _ y t ht hsub hdis hvol
  have hs := Real.sqrt_pos.2 hσ
  have hcov : (⋃ i, openSquare (y i) (t i)) =ᵐ[volume] openSquare z l :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (iUnion_subset hsub), measure_empty], hvol⟩
  set S := ∑' i, ENNReal.ofReal ((t i / l) ^ 2) * defect (openSquare (y i) (t i)) ρ k σ ^ 2
    with hS
  rcases eq_or_ne S ∞ with hT | hT
  · rw [hT]; exact le_top
  have hSS : ENNReal.ofReal √S.toReal ^ 2 = S := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT]
  have key := TK.DefectSharp.proof z l σ (√σ * √S.toReal) ρ k hl hσ hc (by positivity) ?_
  · rw [mul_div_cancel_left₀ _ hs.ne'] at key
    exact (pow_le_pow_left' key 2).trans hSS.le
  intro k' hk' v p hv hsol
  have hc' : IsCoeff (openSquare z l) ρ k' := by
    rcases hk' with rfl | rfl <;> [exact hc; exact hc.neg]
  have hdef : ∀ W, defect W ρ k' σ = defect W ρ k σ := fun W => by
    rcases hk' with rfl | rfl <;> [rfl; exact Coarse.defect_neg W ρ k σ]
  have hG : IntegrableOn (fun x => flux ρ k' p x - σ • p x) (openSquare z l) :=
    ((hc'.memLp_flux hv.gradMemLp).sub (hv.gradMemLp.const_smul σ)).integrable one_le_two
  have h1 := enorm_average_le hl ht hdis hcov hG
  have h2 : ‖⨍ x in openSquare z l, (flux ρ k' p x - σ • p x)‖ₑ ≤ ENNReal.ofReal √σ *
      ∑' i, ENNReal.ofReal ((t i / l) ^ 2) * (defect (openSquare (y i) (t i)) ρ k σ *
        ENNReal.ofReal (avgEnergy (openSquare (y i) (t i)) ρ p)) := by
    refine h1.trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h := TK.FluxGradient.proof (y i) (t i) σ ρ k' (ht i) hσ (hc'.mono (hsub i)) v p
      (hv.mono (Norms.isOpen_openSquare _ _) (hsub i))
      (weakSol_mono (Norms.isOpen_openSquare z l).measurableSet (hsub i) hsol)
    rw [hdef] at h
    refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
    ring
  have h3 := sq_tsum_le (fun i => ENNReal.ofReal ((t i / l) ^ 2))
    (fun i => defect (openSquare (y i) (t i)) ρ k σ)
    (fun i => ENNReal.ofReal (avgEnergy (openSquare (y i) (t i)) ρ p))
  rw [tsum_energy hl ht hsub hdis hcov hc hv.gradMemLp, ← hS, ← hSS, ← mul_pow] at h3
  have h4 := h2.trans (mul_le_mul' le_rfl ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3))
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hs.le, ← ofReal_norm,
    ← mul_assoc] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (avgEnergy_nonneg _ _ _))).1 h4

end PlanarDrift
