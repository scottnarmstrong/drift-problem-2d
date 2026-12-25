module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.Lines.Pairing
public import PlanarDrift.Proofs.Residual.Comparison.Equation
import PlanarDrift.Proofs.Bg.Basic.Square

/-! What the event `𝒢(□)` of Definition 11.3 gives in units of `s` with the origin in the
centre of the square, §11.3: in a square `3V` in the halo the residual is of order `δ` in `C^{1/8}`,
and the excess is at most `C δ`, by Lemma 6.2 (iii). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

variable {μ : Measure Drift} {Q η P δ s : ℝ} {N : ℕ} {X : Plane} {d : Drift}

lemma mem_halo (hs : 0 < s) (u : Plane) :
    X + s • u ∈ openSquare X (N * s) ↔ u ∈ openSquare 0 N := by
  have h := Norms.mem_openSquare_aff (z := X) (c := 0) (t := N) hs u
  rwa [smul_zero, add_zero, mul_comm s] at h

lemma rpow_exponents {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    t ^ (99 / 100 : ℝ) ≤ 2 * t ^ (1 / 8 : ℝ) ∧ t ≤ 2 * t ^ (1 / 8 : ℝ) := by
  rcases le_total t 1 with h | h
  · have hp : 0 ≤ t ^ (1 / 8 : ℝ) := by positivity
    have h3 : t ^ (99 / 100 : ℝ) ≤ t ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' h0 h (by norm_num) (by norm_num)
    have h4 : t ≤ t ^ (1 / 8 : ℝ) := Real.self_le_rpow_of_le_one h0 h (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · have h3 : 1 ≤ t ^ (1 / 8 : ℝ) := Real.one_le_rpow h (by norm_num)
    have h4 : t ^ (99 / 100 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_one] at h4
    exact ⟨by linarith, by linarith⟩

/-- The first condition of `𝒢(□)` in units of `s`. -/
theorem residual_bounds (hG : IsGoodHalo μ Q η P N δ s X d) (hs : 0 < s) (hN : 3 ≤ N)
    (hδ : 0 ≤ δ) : (∀ u ∈ openSquare 0 N, ‖rescale X s (s • residual η d s) u‖ ≤ δ) ∧
      ∀ (y : Plane) (l : ℝ), 0 < l → l ≤ N → openSquare y l ⊆ openSquare 0 N →
        Lines.HBound y l (2 * δ) (rescale X s (s • residual η d s)) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNs : 0 < N * s := by positivity
  have h1 : holderNorm (99 / 100) X (N * s) (residual η d s) ≤ ENNReal.ofReal (δ / (N * s)) := by
    rw [ENNReal.ofReal_div_of_pos hNs, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hNs).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hG.residual
  obtain ⟨h2, h3⟩ := Norms.holderNorm_bounds hNs (by positivity) h1
  have e1 : s * (δ / (N * s)) = δ / N := by field_simp
  have e2 : δ / N ≤ δ := div_le_self hδ (by linarith)
  have b1 : ∀ u ∈ openSquare 0 N, ‖rescale X s (s • residual η d s) u‖ ≤ δ := fun u hu => by
    have := h2 _ ((mem_halo hs u).2 hu)
    change ‖s • residual η d s (X + s • u)‖ ≤ δ
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left this hs.le).trans (e1.trans_le e2)
  refine ⟨b1, fun y l hl hlN hsub => ⟨fun u hu => (b1 u (hsub hu)).trans (by linarith),
    fun u hu v hv => ?_⟩⟩
  have h4 := h3 _ ((mem_halo hs u).2 (hsub hu)) _ ((mem_halo hs v).2 (hsub hv))
  change ‖s • residual η d s (X + s • u) - s • residual η d s (X + s • v)‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  have e3 : ‖X + s • u - (X + s • v)‖ / (N * s) = ‖u - v‖ / N := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    field_simp
  rw [e3] at h4
  have h5 : ‖u - v‖ / N ≤ ‖u - v‖ / l := div_le_div_of_nonneg_left (norm_nonneg _) hl hlN
  have h6 : ‖u - v‖ / l ≤ 2 := (div_le_iff₀ hl).2 (Basic.norm_sub_le_two_mul_side hu hv)
  have h7 : (‖u - v‖ / N) ^ (99 / 100 : ℝ) ≤ 2 * (‖u - v‖ / l) ^ (1 / 8 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) h5 (by norm_num)).trans
      (rpow_exponents (by positivity) h6).1
  calc _ ≤ s * (δ / (N * s) * (‖u - v‖ / N) ^ (99 / 100 : ℝ)) := mul_le_mul_of_nonneg_left h4 hs.le
    _ = δ / N * (‖u - v‖ / N) ^ (99 / 100 : ℝ) := by rw [← mul_assoc, e1]
    _ ≤ δ * (2 * (‖u - v‖ / l) ^ (1 / 8 : ℝ)) :=
        mul_le_mul e2 h7 (by positivity) hδ
    _ = _ := by ring

lemma subCentre_affine (hN : (N : ℝ) ≠ 0) (K : Fin 2 → Fin N) :
    X + s • subCentre 0 N N K = subCentre X (N * s) N K := by
  ext i
  simp only [subCentre, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp
  ring

/-- The second condition of `𝒢(□)`: the excess in a square `3V` in the halo. -/
theorem exists_excess_le (hA : CG.Affine.Stmt) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (X : Plane) (d : Drift),
      IsGoodHalo μ Q η P N δ s X d → 0 < s → 3 ≤ N → 0 ≤ δ → 0 < runningDiffusivity μ η s →
      ∀ y : Plane, openSquare y 3 ⊆ openSquare 0 N →
        IsCoeff (openSquare y 3) (rescale X s (density η d s)) (rescale X s (stream η d s)) →
        excess y 3 (rescale X s (density η d s)) (rescale X s (stream η d s))
          (runningDiffusivity μ η s) ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, h⟩ := TK.SquaresCover.proof
  refine ⟨max 1 C, le_max_left _ _, fun μ Q η P N δ s X d hG hs hN hδ hσ y hy hc => ?_⟩
  have hN0 : 0 < N := by omega
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have e1 : (N : ℝ) / N = 1 := div_self hN0'.ne'
  have hd := Triadic.pairwise_disjoint_subSquare 0 hN0'.le N
  have hv := Triadic.volume_subSquares_compl 0 hN0' hN0
  rw [e1] at hd hv
  have key := h y 3 1 (runningDiffusivity μ η s) δ _ _
    (Finset.univ.image fun K => subCentre 0 N N K) (by norm_num) one_pos hσ hc ?_ ?_ ?_
  · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_left (by norm_num : (1 : ℝ) / 3 ≤ 1), Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  · intro a ha a' ha' hne
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨K', -, rfl⟩ := Finset.mem_image.1 ha'
    exact hd fun e => hne (by rw [e])
  · refine measure_mono_null (sdiff_subset_sdiff hy ?_) hv
    refine iUnion_subset fun K => ?_
    exact subset_biUnion_of_mem (u := fun y => openSquare y 1)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ K)))
  · intro a ha
    obtain ⟨K, -, rfl⟩ := Finset.mem_image.1 ha
    rw [(hA X _ s 1 _ _ _ hs one_pos).2.2, mul_one, subCentre_affine hN0'.ne']
    exact hG.excess K

end PlanarDrift.Comparison
