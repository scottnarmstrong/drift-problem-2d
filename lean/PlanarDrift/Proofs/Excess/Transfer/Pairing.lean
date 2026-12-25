module

public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Bg.FracNorms.Duality
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Pairings of fields of the orders `-s` and `s` as real inequalities, the averages of a field of
order `-s`, and the multiplication by scalar functions, for Lemma 12.3 (§12.3). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.TransferPf

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z : Plane} {l s : ℝ}

/-- A bounded function. -/
lemma avgNorm_le_sup {F : Type*} [NormedAddCommGroup F] (hl : 0 < l) {M : ℝ} (p : ℝ≥0∞)
    {f : Plane → F} (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : ∀ x ∈ openSquare z l, ‖f x‖ ≤ M) : avgNorm p z l f ≤ ENNReal.ofReal M := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h1 : ∀ᵐ x ∂squareMeasure z l, ‖f x‖ ≤ M := Norms.ae_squareMeasure
    ((ae_restrict_mem (Norms.isOpen_openSquare z l).measurableSet).mono h)
  refine (eLpNorm_le_of_ae_bound (NormsGrid.aesm_squareMeasure hf) h1).trans (le_of_eq ?_)
  simp

lemma posNorm_const_le [CompleteSpace E] (hl : 0 < l) (s : ℝ) (c : E) :
    posNorm s z l (fun _ => c) ≤ ENNReal.ofReal ‖c‖ := by
  have h0 : fracSq s z l (fun _ => c) = 0 := by
    have h := NormsGrid.fracSq_sub_const (z := z) hl s c (g := fun _ => c)
      (by have := Spaces.isFiniteMeasure_openSquare z l; exact memLp_const c)
    rw [← h]
    have hz : ∀ i x, cellMean z l i (fun _ : Plane => c - c) x = 0 := fun i x => by
      simp [cellMean]
    simp only [fracSq, hz]
    simp [avgNorm]
  rw [posNorm, h0, add_zero, FracNorms.sq_rpow_half]
  exact avgNorm_le_sup hl 2 aestronglyMeasurable_const fun _ _ => le_rfl

/-- The pairing of the orders `-s` and `s`, with real bounds. -/
lemma pairing_abs {G Ψ : Plane → E} (hl : 0 < l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : negNorm s z l G ≤ ENNReal.ofReal a) (hΨ : posNorm s z l Ψ ≤ ENNReal.ofReal b) :
    |⨍ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ a * b := by
  have h := (FracNorms.pairing_abs_le (G := G) hl s
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΨ)).trans (mul_le_mul' hG hΨ)
  rwa [← ENNReal.ofReal_mul ha, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

lemma norm_le_of_inner {u : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ p : E, |⟪u, p⟫| ≤ B * ‖p‖) :
    ‖u‖ ≤ B := by
  have h1 := h u
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right h1 h0

/-- The average of a field is bounded by its norm of order `-s`. -/
lemma norm_average_le [CompleteSpace E] {G : Plane → E} (hl : 0 < l) {a : ℝ} (ha : 0 ≤ a)
    (hG2 : MemLp G 2 (volume.restrict (openSquare z l)))
    (hG : negNorm s z l G ≤ ENNReal.ofReal a) : ‖⨍ x in openSquare z l, G x‖ ≤ a := by
  refine norm_le_of_inner ha fun p => ?_
  have h := pairing_abs hl ha (norm_nonneg p) hG (posNorm_const_le hl s p)
  have := Spaces.isFiniteMeasure_openSquare z l
  have e : ⨍ x in openSquare z l, ⟪G x, p⟫ = ⟪⨍ x in openSquare z l, G x, p⟫ := by
    rw [setAverage_eq, setAverage_eq, real_inner_smul_left, smul_eq_mul]
    congr 1
    simp only [real_inner_comm p]
    exact integral_inner (hG2.integrable one_le_two) p
  rwa [e] at h

/-! ### Products -/

lemma holder_smul_id {α : ℝ} (a : Plane → ℝ) :
    holderNorm α z l (fun x => a x • ContinuousLinearMap.id ℝ E) ≤ holderNorm α z l a := by
  have h (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ E‖ₑ ≤ ‖c‖ₑ := by
    rw [enorm_smul]
    refine mul_le_of_le_one_right' ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
  rw [holderNorm, holderNorm]
  gcongr with x _ x _ y _
  · exact h _
  · rw [← sub_smul]; exact h _

lemma holder_toSpan {α : ℝ} (e : Plane → E) :
    holderNorm α z l (fun x => ContinuousLinearMap.toSpanSingleton ℝ (e x)) ≤
      holderNorm α z l e := by
  have h (c : E) : ‖ContinuousLinearMap.toSpanSingleton ℝ c‖ₑ = ‖c‖ₑ := by
    rw [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton, ofReal_norm]
  have h2 (c c' : E) : ContinuousLinearMap.toSpanSingleton ℝ c -
      ContinuousLinearMap.toSpanSingleton ℝ c' =
        ContinuousLinearMap.toSpanSingleton ℝ (c - c') := by
    ext; simp
  simp only [holderNorm, h2, h, le_refl]

/-- (6.12) for the multiplication by a scalar function and by a field, with the exponent
`9/10` or one. -/
lemma exists_product (hs : 0 < s) (hs2 : s < 1 / 2) {α : ℝ} (hα : s < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ), 0 < l →
      (∀ a : Plane → ℝ, holderNorm α z l a ≤ ENNReal.ofReal K → ∀ G : Plane → Plane,
        negNorm s z l (fun x => a x • G x) ≤ ENNReal.ofReal (C * K) * negNorm s z l G) ∧
      ∀ e : Plane → Plane, holderNorm α z l e ≤ ENNReal.ofReal K → ∀ f : Plane → ℝ,
        posNorm s z l (fun x => f x • e x) ≤ ENNReal.ofReal (C * K) * posNorm s z l f := by
  obtain ⟨C, hC, H⟩ := TK.Product.proof s α hs hs2 hα hα1
  refine ⟨C, hC, fun z l K hl => ⟨fun a ha G => ?_, fun e he f => ?_⟩⟩
  · have h := (H Plane Plane z l K hl _ ((holder_smul_id a).trans ha) G).2
    simpa using h
  · have h := (H ℝ Plane z l K hl _ ((holder_toSpan e).trans he) f).1
    simpa using h

end PlanarDrift.TransferPf
