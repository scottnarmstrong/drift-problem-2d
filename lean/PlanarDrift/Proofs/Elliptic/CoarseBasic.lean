module

public import PlanarDrift.Defs.Coarse
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Basic facts on the coarse-grained form, the defect and the excess of
`PlanarDrift/Defs/Coarse.lean`: the transposed field `(ρ, -k)` has the same defect and excess, the
constant competitors, and the excess of `σ I` relative to `σ` is zero. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Coarse

open Norms

variable {z : Plane} {l : ℝ}

lemma rot_neg (x : Plane) : rot (-x) = -rot x := by ext i; fin_cases i <;> simp [rot]

/-- The form of the transposed field, §3.3: `(p, q) · 𝐀(𝐚ᵗ) (p, q) = (p, -q) · 𝐀(𝐚) (p, -q)`. -/
theorem coarseForm_neg (V : Set Plane) (ρ k : Plane → ℝ) (p q : Plane) :
    coarseForm V ρ (-k) p q = coarseForm V ρ k p (-q) := by
  have key : ∀ (k : Plane → ℝ) (q : Plane),
      coarseValues V ρ (-k) p q ⊆ coarseValues V ρ k p (-q) := by
    rintro k q m ⟨φ, r, G, h1, h2, rfl⟩
    refine ⟨φ, r, -G, h1, ⟨h2.1.neg, fun v t hv => ?_⟩, ?_⟩
    · simp only [Pi.neg_apply, inner_neg_left, integral_neg, h2.2 v t hv, neg_zero]
    · refine congrArg _ (funext fun x => ?_)
      have : -q + (-G) x + k x • rot (p + r x) = -(q + G x + (-k) x • rot (p + r x)) := by
        simp only [Pi.neg_apply, neg_smul]; abel
      rw [this, norm_neg]
  refine congrArg sInf (Subset.antisymm (key k q) ?_)
  have := key (-k) (-q)
  rwa [neg_neg, neg_neg] at this

/-- The first half of (12.3): the defects of `𝐚` and `𝐚ᵗ` are equal. -/
theorem defect_neg (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) :
    defect V ρ (-k) σ = defect V ρ k σ := by
  refine iSup_congr fun e => iSup_congr fun _ => ?_
  refine (Equiv.neg ℝ).surjective.iSup_congr _ fun t => ?_
  have h : (-t = 1 ∨ -t = -1) ↔ (t = 1 ∨ t = -1) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  simp only [Equiv.neg_apply, h, coarseForm_neg, neg_mul, neg_smul]

/-- Defect and excess do not distinguish `𝐚` and `𝐚ᵗ`. -/
theorem excess_neg (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ : ℝ) :
    excess z l ρ (-k) σ = excess z l ρ k σ := by simp only [excess, defect_neg]

/-- The constant competitors: `(p, q) · 𝐀 (p, q)` is at most the average of the integrand for
`F = p`, `G = q`. -/
theorem coarseForm_le {V : Set Plane} {ρ : Plane → ℝ} (hρ : ∀ᵐ x ∂volume.restrict V, 0 ≤ ρ x)
    (k : Plane → ℝ) (p q : Plane) :
    coarseForm V ρ k p q ≤ ⨍ x in V, (ρ x * ‖p‖ ^ 2 + (ρ x)⁻¹ * ‖q + k x • rot p‖ ^ 2) := by
  refine csInf_le ⟨0, ?_⟩ ⟨0, 0, 0, IsH10.zero, ⟨MemLp.zero, by simp⟩, by simp⟩
  rintro m ⟨φ, r, G, -, -, rfl⟩
  rw [setAverage_eq]
  refine smul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hρ] with x hx
  positivity

/-- The excess of `σ I` relative to `σ` is zero, §3.3. -/
theorem excess_const (hl : 0 < l) {σ : ℝ} (hσ : 0 < σ) :
    excess z l (fun _ => σ) (fun _ => 0) σ = 0 := by
  simp only [excess, defect, ENNReal.iSup_eq_zero, mul_eq_zero]
  intro i K
  refine Or.inr fun e he t ht =>
    ENNReal.ofReal_eq_zero.2 (le_of_eq (Real.sqrt_eq_zero_of_nonpos ?_))
  have h1 := coarseForm_le (V := cell z l i K) (ρ := fun _ => σ) (ae_of_all _ fun _ => hσ.le)
    (fun _ => 0) ((√σ)⁻¹ • e) ((t * √σ) • e)
  have hv : volume.real (cell z l i K) ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨Spaces.volume_openSquare_ne_zero _ (by positivity), Spaces.volume_openSquare_ne_top _ _⟩
  have h2 : σ * ‖(√σ)⁻¹ • e‖ ^ 2 + σ⁻¹ * ‖(t * √σ) • e + (0 : ℝ) • rot ((√σ)⁻¹ • e)‖ ^ 2 = 2 := by
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    rw [zero_smul, add_zero, norm_smul, norm_smul, he, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, ht2, inv_pow, Real.sq_sqrt hσ.le]
    field_simp
    norm_num
  rw [h2, setAverage_const] at h1
  · linarith
  · exact fun h => hv (by simp [Measure.real, h])
  · exact Spaces.volume_openSquare_ne_top _ _

end PlanarDrift.Coarse
