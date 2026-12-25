module

public import PlanarDrift.Defs.Residual
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Model.Gauge

/-! Lemma 11.10, Step 4, §11.5: if the length `s` is close to `1` and `η` is small, then
`𝒢(□)` holds for every drift, by l.BC.series. -/

public section

open Real MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.ResParams

/-- The normalized `C^{.99}` norm of a bounded Lipschitz field on a square of side `l ≥ 1`. -/
lemma holderNorm_le_of_lipschitz {f : Plane → Plane} {z : Plane} {l M : ℝ} (hl : 1 ≤ l)
    (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) (hlip : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖) :
    holderNorm (99 / 100) z l f ≤ ENNReal.ofReal (3 * M * l) := by
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
  set B : ℝ := M * (2 * l) ^ (1 / 100 : ℝ) with hB
  have hB0 : 0 ≤ B := mul_nonneg hM (rpow_nonneg (by linarith) _)
  have h1 : (⨆ x ∈ openSquare z l, ‖f x‖ₑ) ≤ ENNReal.ofReal M :=
    iSup₂_le fun x _ => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x)
  have h2 : (⨆ x ∈ openSquare z l, ⨆ y ∈ openSquare z l,
      ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ (99 / 100 : ℝ)) ≤ ENNReal.ofReal B := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
    have hxy : ‖x - y‖ ≤ 2 * l := by
      have h3 : ∀ i : Fin 2, |(x - y) i| ≤ l := fun i => by
        have a := hx i
        have b := hy i
        have := abs_sub_le (x i) (z i) (y i)
        rw [abs_sub_comm (z i)] at this
        change |x i - y i| ≤ l
        linarith
      have h4 : ‖x - y‖ ≤ |(x - y) 0| + |(x - y) 1| := by
        set v := x - y
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
      have := h3 0
      have := h3 1
      linarith
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul hB0]
    refine ENNReal.ofReal_le_ofReal ((hlip x y).trans ?_)
    have e : ‖x - y‖ = ‖x - y‖ ^ (1 / 100 : ℝ) * ‖x - y‖ ^ (99 / 100 : ℝ) := by
      rw [← rpow_add' (norm_nonneg _) (by norm_num)]; norm_num
    calc M * ‖x - y‖ = M * ‖x - y‖ ^ (1 / 100 : ℝ) * ‖x - y‖ ^ (99 / 100 : ℝ) := by
          rw [mul_assoc, ← e]
      _ ≤ B * ‖x - y‖ ^ (99 / 100 : ℝ) := by
          rw [hB]; gcongr
  have h5 : l ^ (99 / 100 : ℝ) * B ≤ 2 * M * l := by
    have h6 : (2 * l) ^ (1 / 100 : ℝ) ≤ 2 * l ^ (1 / 100 : ℝ) := by
      rw [mul_rpow (by norm_num) hl0.le]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hl0.le _)
      exact (rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq (rpow_one 2)
    have h7 : l ^ (99 / 100 : ℝ) * l ^ (1 / 100 : ℝ) = l := by
      rw [← rpow_add hl0]; norm_num
    calc l ^ (99 / 100 : ℝ) * B
        ≤ l ^ (99 / 100 : ℝ) * (M * (2 * l ^ (1 / 100 : ℝ))) := by
          rw [hB]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hM)
            (rpow_nonneg hl0.le _)
      _ = 2 * M * (l ^ (99 / 100 : ℝ) * l ^ (1 / 100 : ℝ)) := by ring
      _ = 2 * M * l := by rw [h7]
  unfold holderNorm
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans ?_
  rw [← ENNReal.ofReal_mul (rpow_nonneg hl0.le _),
    ← ENNReal.ofReal_add hM (mul_nonneg (rpow_nonneg hl0.le _) hB0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : M ≤ M * l := le_mul_of_one_le_right hM hl
  linarith

/-- A function bounded by `C` has normalized `L⁴` norm at most `C`. -/
lemma avgNorm_le_of_bound {f : Plane → ℝ} {z : Plane} {l C : ℝ} (hl : 0 < l)
    (hfm : AEStronglyMeasurable f (squareMeasure z l)) (hf : ∀ x, |f x| ≤ C) :
    avgNorm 4 z l f ≤ ENNReal.ofReal C := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  refine (eLpNorm_le_of_ae_bound (C := C) hfm (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact hf x
  · rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- `𝒢(□)` for a drift of small strength: the three conditions from bounds of the gauge. -/
lemma goodHalo_of_bounds {μ : Measure Drift} {Q η P δ s M : ℝ} {N : ℕ} {x : Plane} {b : Drift}
    (hE : BC.ExcessBound.Stmt) (hs : 1 ≤ s) (hs2 : s ≤ 2) (hN : 1 ≤ N)
    (hcont : Continuous (density η b s)) (hk : Continuous (stream η b s))
    (hρ : ∀ y, |density η b s y - 1| ≤ 1 / 4) (hρ' : ∀ y, |density η b s y - 1| ≤ M)
    (hk' : ∀ y, |stream η b s y| ≤ M) (hk4 : ∀ y, |stream η b s y| ≤ 1 / 4)
    (hdiff : Differentiable ℝ (residual η b s)) (hM : 0 ≤ M)
    (he : ∀ y, ‖residual η b s y‖ ≤ M) (hde : ∀ y, ‖fderiv ℝ (residual η b s) y‖ ≤ M)
    (hσ : |runningDiffusivity μ η s - 1| ≤ M) (hσ4 : |runningDiffusivity μ η s - 1| ≤ 1 / 4)
    (hδ : 12 * M * N ^ 2 ≤ δ) (hg : 0 < coupling η Q s) (hg4 : coupling η Q s ≤ 1 / 4)
    (hP : 1 ≤ P) : IsGoodHalo μ Q η P N δ s x b := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ (N : ℝ) * s := one_le_mul_of_one_le_of_one_le hN' hs
  have hl0 : 0 < (N : ℝ) * s := lt_of_lt_of_le one_pos hl
  have hlip : ∀ x y, ‖residual η b s x - residual η b s y‖ ≤ M * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hde z)
      (mem_univ y) (mem_univ x)
  refine ⟨?_, fun K => ?_, ?_⟩
  · refine (mul_le_mul_right (holderNorm_le_of_lipschitz hl hM he hlip) _).trans ?_
    rw [← ENNReal.ofReal_mul hl0.le]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδ)
    have h1 : s ^ 2 ≤ 4 := by nlinarith
    have h2 : 0 ≤ M * (N : ℝ) ^ 2 := mul_nonneg hM (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  · have hco : IsCoeff (openSquare (subCentre x (N * s) N K) s) (density η b s) (stream η b s) :=
      ⟨hcont.aestronglyMeasurable, hk.aestronglyMeasurable, 2, two_pos, .of_forall fun y => by
        have h1 := abs_le.1 (hρ y)
        exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith [hk4 y]⟩⟩
    have h4 := abs_le.1 hσ4
    refine (hE _ s (runningDiffusivity μ η s) (3 * M) _ _ hs0 hco (by linarith [h4.1])
      (by linarith) (.of_forall fun y => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h1 := abs_le.1 (hρ y)
      refine ⟨by linarith [h1.1], ?_⟩
      have h2 : |density η b s y - runningDiffusivity μ η s| ≤ 2 * M := by
        have := abs_sub_le (density η b s y) 1 (runningDiffusivity μ η s)
        rw [abs_sub_comm 1] at this
        linarith [hρ' y]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (hk' y) 2
      rw [sq_abs] at h3 h5
      nlinarith [sq_nonneg M]
    · have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
      have h2 := mul_le_mul_of_nonneg_left h1 hM
      linarith
  · have h1 : ∀ y, |density η b s y| ≤ 2 := fun y => by
      have h := abs_le.1 (hρ y)
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : ∀ y, |(density η b s y)⁻¹| ≤ 2 := fun y => by
      have h := abs_le.1 (hρ y)
      have h3 : 3 / 4 ≤ density η b s y := by linarith [h.1]
      rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
    refine (add_le_add (avgNorm_le_of_bound hl0 hcont.aestronglyMeasurable h1)
      (avgNorm_le_of_bound hl0 hcont.aestronglyMeasurable.inv₀ h2)).trans ?_
    rw [← ENNReal.ofReal_add zero_le_two zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 4 ≤ (coupling η Q s)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hg]; linarith
    have h4 : (coupling η Q s)⁻¹ ≤ coupling η Q s ^ (-P) := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_ge hg (by linarith) (by linarith)
    linarith

end PlanarDrift.ResParams
