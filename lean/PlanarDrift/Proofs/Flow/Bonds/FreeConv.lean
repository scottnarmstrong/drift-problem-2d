module

public import PlanarDrift.Proofs.Flow.Bonds.Norms
public import PlanarDrift.Proofs.Flow.Bonds.KernelBounds
import PlanarDrift.Proofs.Bg.Basic.Square

/-! The convolution of `yukawa θ` with a source as a datum at a point of `ℤ²`: bounds of its norm
and of its distance from the constants and from a linear function, by bounds of the kernel
(§7.6).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowBonds

theorem isLocalFun_source (u : SourceSpace) : IsLocalFun u.fn where
  memLp := (eLpNorm_source_le u).trans_lt ENNReal.ofReal_lt_top
  zero x hx := source_outside u fun h => hx fun i => (h i).trans_le (by norm_num)

theorem ae_integrable_yconv {θ : ℝ} (hθ : 0 < θ) {u : Plane → ℝ} (hu : IsLocalFun u) (a : Plane) :
    ∀ᵐ y, Integrable fun y' => yukawa θ (y + a - y') * u y' := by
  filter_upwards [(integrable_prod_kernel (Kernels.integrable_yukawa hθ) hu.integrable a
    ).prod_right_ae] with y hy
  exact hy.congr (.of_forall fun y' => by simp [mul_comm])

theorem ae_integrable_yconvGrad {θ : ℝ} (hθ : 0 < θ) {u : Plane → ℝ} (hu : IsLocalFun u)
    (a : Plane) : ∀ᵐ y, Integrable fun y' => u y' • ∇ (yukawa θ) (y + a - y') :=
  (integrable_prod_kernel (Kernels.integrable_gradient_yukawa hθ) hu.integrable a).prod_right_ae

/-- The convolution as a datum, with a bound of the norm. -/
theorem exists_datum_norm : ∃ c : ℝ, 0 < c ∧ ∀ (ℓ : ℕ) (θ α β : ℝ) (a : Plane)
    (u : SourceSpace) (hθ : 0 < θ) (hℓ : (1 : ℝ) ≤ ℓ), 0 ≤ α → 0 ≤ β →
    (∀ z ∈ openSquare a (ℓ + 3), z ≠ 0 →
      ‖yukawa θ z‖ ≤ α + β * ‖z‖⁻¹ ∧ ‖∇ (yukawa θ) z‖ ≤ α + β * ‖z‖⁻¹) →
    ‖LocalSpace.ofH1 (isH1_yconv hθ (isLocalFun_source u) a hℓ)‖ ≤
      c * (α + β) * (ℓ : ℝ) ^ 3 * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_conv_le
  refine ⟨6 * c, by positivity, fun ℓ θ α β a u hθ hℓ hα hβ hk => ?_⟩
  have hu := isLocalFun_source u
  have h1 := isH1_yconv hθ hu a hℓ
  have hn := norm_nonneg u
  have hb : ∀ X : ℝ≥0∞, X ≤ ENNReal.ofReal (c * (α + β) * (ℓ : ℝ) ^ 2) * eLpNorm u.fn 2 volume →
      X ≤ ENNReal.ofReal (c * (α + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖)) := fun X hX => by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hX.trans (mul_le_mul_right (eLpNorm_source_le u) _)
  have h2 := l2_le (by positivity) (hb _ (h ℝ (yukawa θ) u.fn a ℓ α β hℓ hα hβ
    hu.memLp.aestronglyMeasurable hu.zero (fun z hz h0 => (hk z hz h0).1) _
    h1.memLp.aestronglyMeasurable
      (.of_forall fun y => by simp only [yconv, smul_eq_mul, mul_comm])))
  have h3 := l2_le (by positivity) (hb _ (h Plane (∇ (yukawa θ)) u.fn a ℓ α β hℓ hα hβ
    hu.memLp.aestronglyMeasurable hu.zero (fun z hz h0 => (hk z hz h0).2) _
    h1.gradMemLp.aestronglyMeasurable (.of_forall fun y => rfl)))
  refine (norm_ofH1_le hℓ h1).trans ?_
  set X := c * (α + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖) with hX
  have hX0 : 0 ≤ X := by positivity
  calc _ ≤ X + ℓ * X := by gcongr
    _ ≤ 2 * (ℓ * X) := by nlinarith
    _ = _ := by rw [hX]; ring

/-- The distance of a combination of two convolutions from a linear function. -/
theorem exists_datum_osc (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (ℓ : ℕ)
    (θ θ' b b' α β : ℝ) (a v : Plane) (u : SourceSpace) (w : LocalSpace ℓ), 0 < θ → 0 < θ' →
    3 ≤ ℓ → 0 ≤ α → 0 ≤ β →
    (∀ z ∈ openSquare a (ℓ + 3), z ≠ 0 →
      ‖b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z - v‖ ≤ α + β * ‖z‖⁻¹) →
    (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      w.fn y = b * yconv θ u.fn a y + b' * yconv θ' u.fn a y) →
    (w - u.integral • ∑ j, v j • LocalSpace.coord ℓ j).osc ≤
      c * (α + β) * (ℓ : ℝ) ^ 3 * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_conv_le
  obtain ⟨c', hc', ho⟩ := exists_osc_le
  refine ⟨3 * c * c', by positivity, fun ℓ θ θ' b b' α β a v u w hθ hθ' hℓ hα hβ hk hw => ?_⟩
  have hu := isLocalFun_source u
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hn := norm_nonneg u
  have h1 := isH1_yconv hθ hu a hℓ1
  have h1' := isH1_yconv hθ' hu a hℓ1
  have h2 := LocalSpace.isH1_of_contDiff (f := fun y : Plane => ⟪v, y⟫)
    (contDiff_const.inner ℝ contDiff_id) 0 ℓ
  have h3 := LocalSpace.isH1_add (LocalSpace.isH1_add (LocalSpace.isH1_smul b h1)
    (LocalSpace.isH1_smul b' h1')) (LocalSpace.isH1_smul (-u.integral) h2)
  have e : w - u.integral • ∑ j, v j • LocalSpace.coord ℓ j = LocalSpace.ofH1 h3 := by
    have e1 : w = LocalSpace.ofH1 (LocalSpace.isH1_add (LocalSpace.isH1_smul b h1)
        (LocalSpace.isH1_smul b' h1')) := by
      refine data_ext hB hℓ ?_
      filter_upwards [hw, fn_ofH1 (LocalSpace.isH1_add (LocalSpace.isH1_smul b h1)
        (LocalSpace.isH1_smul b' h1'))] with y hy1 hy2 hy
      rw [hy1 hy, hy2, indicator_of_mem hy]
      rfl
    rw [sum_coord hB hℓ, ofH1_add (LocalSpace.isH1_add (LocalSpace.isH1_smul b h1)
      (LocalSpace.isH1_smul b' h1')) (LocalSpace.isH1_smul (-u.integral) h2), ofH1_smul _ h2,
      ← e1, neg_smul, ← sub_eq_add_neg]
    rfl
  rw [e]
  refine (ho ℓ hℓ1 _ _ h3).trans ?_
  have hp : eLpNorm (b • yconvGrad θ u.fn a + b' • yconvGrad θ' u.fn a +
      (-u.integral) • ∇ fun y : Plane => ⟪v, y⟫) 2 (volume.restrict (openSquare 0 (ℓ : ℝ))) ≤
      ENNReal.ofReal (c * (α + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (h Plane (fun z => b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z - v) u.fn a ℓ α β hℓ1 hα hβ
      hu.memLp.aestronglyMeasurable hu.zero hk _ h3.gradMemLp.aestronglyMeasurable ?_).trans
      (mul_le_mul_right (eLpNorm_source_le u) _)
    filter_upwards [ae_restrict_of_ae (ae_integrable_yconvGrad hθ hu a),
      ae_restrict_of_ae (ae_integrable_yconvGrad hθ' hu a)] with y i1 i2
    have j1 : Integrable fun y' => b • u.fn y' • ∇ (yukawa θ) (y + a - y') := i1.smul b
    have j2 : Integrable fun y' => b' • u.fn y' • ∇ (yukawa θ') (y + a - y') := i2.smul b'
    have j3 : Integrable fun y' => -(u.fn y' • v) := (hu.integrable.smul_const v).neg
    have j4 : Integrable fun y' => b • u.fn y' • ∇ (yukawa θ) (y + a - y') +
      b' • u.fn y' • ∇ (yukawa θ') (y + a - y') := j1.add j2
    simp only [Pi.add_apply, Pi.smul_apply, FluxDefect.gradient_inner_left, yconvGrad]
    rw [← integral_smul, ← integral_smul, SourceSpace.integral, neg_smul, ← integral_smul_const,
      ← integral_neg, ← integral_add j1 j2, ← integral_add j4 j3]
    refine integral_congr_ae (.of_forall fun y' => ?_)
    module
  have h4 := l2_le (by positivity) hp
  calc _ ≤ c' * ℓ * (c * (α + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖)) := by gcongr
    _ = _ := by ring

/-- The mean value theorem in the square around a point which is not close to `0`. -/
theorem norm_sub_centre_le {F : Plane → Plane} {a : Plane} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {B : ℝ}
    (hd : ∀ w ∈ openSquare a (ℓ + 3), DifferentiableAt ℝ F w)
    (hb : ∀ w ∈ openSquare a (ℓ + 3), ‖fderiv ℝ F w‖ ≤ B) {z : Plane}
    (hz : z ∈ openSquare a (ℓ + 3)) : ‖F z - F a‖ ≤ B * (2 * ℓ) := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ha : a ∈ openSquare a (ℓ + 3) := fun i => by simp; positivity
  have h1 := (Basic.convex_openSquare a (ℓ + 3)).norm_image_sub_le_of_norm_fderiv_le hd hb ha hz
  have h2 := norm_square_le hz
  have h3 : 0 ≤ B := (norm_nonneg _).trans (hb a ha)
  exact h1.trans (by gcongr; linarith)

/-- Constants are powers of `ℓ`. -/
theorem exists_nat_power (c : ℝ) (k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ D : ℕ, C ≤ D → ∀ ℓ : ℕ, 1 ≤ ℓ →
    c * (ℓ : ℝ) ^ k ≤ D * (ℓ : ℝ) ^ D := by
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine ⟨n + k + 1, by omega, fun D hD ℓ hℓ => ?_⟩
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (n : ℝ) ≤ D := by exact_mod_cast (by omega : n ≤ D)
  calc c * (ℓ : ℝ) ^ k ≤ D * (ℓ : ℝ) ^ k := by gcongr; linarith
    _ ≤ _ := by gcongr; omega

end PlanarDrift.FlowBonds
