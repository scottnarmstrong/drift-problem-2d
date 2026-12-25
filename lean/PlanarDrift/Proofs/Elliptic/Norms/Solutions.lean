module

public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
public import PlanarDrift.Proofs.Elliptic.SourceApi
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The Dirichlet problem for `-σ Δw + α w = ∇·G + q` in a square with constant `σ > 0`, `α ≥ 0`
(§6.3): existence, test functions in `H¹₀`, differences and the energy bound. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.NormsPf

open NormsGrid

variable {z : Plane} {l σ α : ℝ} {G G' r r' : Plane → Plane} {q w w' : Plane → ℝ}

lemma isCoeff_const (hσ : 0 < σ) (U : Set Plane) : IsCoeff U (fun _ => σ) 0 where
  aestronglyMeasurable_rho := aestronglyMeasurable_const
  aestronglyMeasurable_k := aestronglyMeasurable_const
  bounds := by
    refine ⟨σ + σ⁻¹, by positivity, .of_forall fun x => ⟨?_, ?_, ?_⟩⟩
    · refine inv_le_of_inv_le₀ hσ ?_
      linarith
    · linarith [inv_pos.2 hσ]
    · simpa using by positivity

/-- `w ∈ H¹₀` with the gradient `r` solves `-σ Δw + α w = ∇·G + q`. -/
structure IsSol (z : Plane) (l σ α : ℝ) (G : Plane → Plane) (q w : Plane → ℝ)
    (r : Plane → Plane) : Prop where
  isH10 : IsH10 (openSquare z l) w r
  sol : ∀ φ ρ, IsH10 (openSquare z l) φ ρ →
    σ * (∫ x in openSquare z l, ⟪r x, ρ x⟫) + α * ∫ x in openSquare z l, w x * φ x =
      (∫ x in openSquare z l, q x * φ x) - ∫ x in openSquare z l, ⟪G x, ρ x⟫

lemma integrable_mul {f g : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    Integrable (fun x => f x * g x) (volume.restrict (openSquare z l)) :=
  hf.integrable_mul hg

lemma IsSol.of_weak (hσ : 0 < σ) (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l))) (hw : IsH10 (openSquare z l) w r)
    (h : IsWeakSol (openSquare z l) (fun _ => σ) 0 G (fun x => q x - α * w x) r) :
    IsSol z l σ α G q w r := by
  refine ⟨hw, fun φ ρ hφ => ?_⟩
  have h1 := Bg.WeakSolH10.proof (openSquare z l) (fun _ => σ) 0 G r (fun x => q x - α * w x)
    (Norms.isOpen_openSquare z l) (isCoeff_const hσ _) hG (hq.sub (hw.memLp.const_mul α))
    hw.gradMemLp h φ ρ hφ
  simp only [flux, Pi.zero_apply, zero_smul, sub_zero, real_inner_smul_left, sub_mul,
    mul_assoc] at h1
  have i1 := integrable_mul hq hφ.memLp
  have i2 := (integrable_mul hw.memLp hφ.memLp).const_mul α
  have i3 : Integrable (fun x => q x * φ x - α * (w x * φ x))
      (volume.restrict (openSquare z l)) := i1.sub i2
  rw [integral_const_mul, integral_sub i3 (Norms.integrable_inner hG hφ.gradMemLp),
    integral_sub i1 i2, integral_const_mul] at h1
  linarith

lemma exists_sol (hσ : 0 < σ) (hα : 0 ≤ α) (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l))) : ∃ w r, IsSol z l σ α G q w r := by
  obtain ⟨w, r, -, h1, h2, -⟩ := Bg.Dirichlet.proof (openSquare z l) (fun _ => σ) 0 α
    (Norms.isOpen_openSquare z l) (Spaces.isBounded_openSquare z l) (isCoeff_const hσ _) hα 0 0
    IsH1.zero G q hG hq
  simp only [Pi.zero_apply, sub_zero] at h1
  exact ⟨w, r, .of_weak hσ hG hq h1 h2⟩

lemma IsSol.sub {q' : Plane → ℝ} (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hG' : MemLp G' 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hq' : MemLp q' 2 (volume.restrict (openSquare z l)))
    (h : IsSol z l σ α G q w r) (h' : IsSol z l σ α G' q' w' r') :
    IsSol z l σ α (fun x => G x - G' x) (fun x => q x - q' x) (fun x => w x - w' x)
      (fun x => r x - r' x) := by
  refine ⟨h.isH10.sub h'.isH10, fun φ ρ hφ => ?_⟩
  have e := h.sol φ ρ hφ
  have e' := h'.sol φ ρ hφ
  simp only [inner_sub_left, sub_mul]
  rw [integral_sub (Norms.integrable_inner h.isH10.gradMemLp hφ.gradMemLp)
      (Norms.integrable_inner h'.isH10.gradMemLp hφ.gradMemLp),
    integral_sub (Norms.integrable_inner hG hφ.gradMemLp)
      (Norms.integrable_inner hG' hφ.gradMemLp),
    integral_sub (integrable_mul h.isH10.memLp hφ.memLp)
      (integrable_mul h'.isH10.memLp hφ.memLp),
    integral_sub (integrable_mul hq hφ.memLp) (integrable_mul hq' hφ.memLp)]
  linarith

lemma toReal_avgNorm_sq {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    (avgNorm 2 z l f).toReal ^ 2 = ⨍ x in openSquare z l, ‖f x‖ ^ 2 := by
  rw [← ENNReal.toReal_pow, avgNorm_sq_eq_ofReal hl hf, Norms.setAverage_eq_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]

lemma average_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hl : 0 < l)
    {f g : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    |⨍ x in openSquare z l, ⟪f x, g x⟫| ≤
      (avgNorm 2 z l f).toReal * (avgNorm 2 z l g).toReal := by
  have h := abs_integral_inner_le hl hf hg
  have ht := ENNReal.mul_ne_top (avgNorm_ne_top hl hf) (avgNorm_ne_top hl hg)
  rw [← Norms.setAverage_eq_integral] at h
  rw [← ENNReal.toReal_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal ht).1 h

/-- The energy bound, uniform in `α ≥ 0`. -/
lemma IsSol.energy (hl : 0 < l) (hσ : 1 / 2 ≤ σ) (hα : 0 ≤ α)
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) (h : IsSol z l σ α G 0 w r) :
    avgNorm 2 z l r ≤ 2 * avgNorm 2 z l G := by
  have hr := h.isH10.gradMemLp
  have e := h.sol w r h.isH10
  simp only [real_inner_self_eq_norm_sq, Pi.zero_apply, zero_mul, integral_zero, zero_sub] at e
  rw [Hoelder.setIntegral_eq_sq_mul hl, Hoelder.setIntegral_eq_sq_mul hl fun x => ⟪G x, r x⟫,
    ← toReal_avgNorm_sq hl hr] at e
  have h1 : 0 ≤ ∫ x in openSquare z l, w x * w x := integral_nonneg fun x => mul_self_nonneg _
  have h2 := (abs_le.1 (average_inner_le hl hG hr)).1
  set a := (avgNorm 2 z l r).toReal with ha
  set b := (avgNorm 2 z l G).toReal with hb
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have h3 : σ * a ^ 2 ≤ b * a := by
    have h4 : l ^ 2 * (σ * a ^ 2) ≤ l ^ 2 * (b * a) := by nlinarith [mul_nonneg hα h1, sq_nonneg l]
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : a ≤ 2 * b := by
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : σ * a ≤ b := le_of_mul_le_mul_right (by linarith) h0
      nlinarith
  rw [← ENNReal.ofReal_toReal (avgNorm_ne_top hl hr), ← ENNReal.ofReal_toReal
    (avgNorm_ne_top hl hG)]
  refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end PlanarDrift.NormsPf
