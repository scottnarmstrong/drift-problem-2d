module

public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Defs.Coarse
public import Mathlib.MeasureTheory.Function.L2Space

/-! More facts on the norms of `PlanarDrift/Defs/Norms.lean`: functions which are
equal almost everywhere, sums, the pairing with functionals on `H¹₀`, and the flux of a field with
bounded coefficients. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Norms

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ}

/-! ### Equality almost everywhere -/

lemma ae_squareMeasure {P : Plane → Prop} (h : ∀ᵐ x ∂volume.restrict (openSquare z l), P x) :
    ∀ᵐ x ∂squareMeasure z l, P x :=
  Measure.ae_smul_measure h _

lemma avgNorm_congr {p : ℝ≥0∞} {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : avgNorm p z l f = avgNorm p z l g :=
  eLpNorm_congr_ae (ae_squareMeasure h)

lemma cell_subset (hl : 0 < l) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    cell z l i k ⊆ openSquare z l := by
  intro x hx j
  have h3 : (0 : ℝ) < 3 ^ i := by positivity
  have h1 := hx j
  simp only [subCentre, Nat.cast_pow, Nat.cast_ofNat] at h1
  rw [abs_lt] at h1 ⊢
  have h2 : ((k j : ℕ) : ℝ) + 1 ≤ 3 ^ i := by exact_mod_cast (k j).2
  have h4 : (0 : ℝ) ≤ ((k j : ℕ) : ℝ) := by positivity
  have h5 : 0 < l / 3 ^ i := by positivity
  have h6 : l / 3 ^ i * 3 ^ i = l := by field_simp
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 h5.le, mul_nonneg h5.le h4]

section NormedSpace

variable [NormedSpace ℝ E]

lemma cellMean_congr (hl : 0 < l) (i : ℕ) {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : cellMean z l i f = cellMean z l i g := by
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ⨍ y in cell z l i k, f y = ⨍ y in cell z l i k, g y :=
    average_congr (ae_mono (Measure.restrict_mono (cell_subset hl i k) le_rfl) h)
  rw [this]

lemma fracSq_congr (hl : 0 < l) (s : ℝ) {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : fracSq s z l f = fracSq s z l g := by
  refine tsum_congr fun i => ?_
  rw [cellMean_congr hl i h, avgNorm_congr (g := fun x => g x - cellMean z l i g x)
    (h.mono fun _ hx => by simp only [hx])]

lemma posNorm_congr (hl : 0 < l) (s : ℝ) {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : posNorm s z l f = posNorm s z l g := by
  rw [posNorm, posNorm, fracSq_congr hl s h, avgNorm_congr h]

lemma posNorm_zero (s : ℝ) (z : Plane) (l : ℝ) : posNorm s z l (0 : Plane → E) = 0 := by
  have h := posNorm_const_smul (z := z) (l := l) s 0 (0 : Plane → E)
  simp only [Pi.zero_apply, smul_zero, enorm_zero, zero_mul] at h
  exact h

lemma fracSemi_le_posNorm (s : ℝ) (Ψ : Plane → E) : fracSemi s z l Ψ ≤ posNorm s z l Ψ :=
  ENNReal.rpow_le_rpow le_add_self (by norm_num)

/-- `‖Ψ - Ψ_i‖ ≤ 3^{-si} [Ψ]_s`. -/
lemma avgNorm_sub_cellMean_le (s : ℝ) (i : ℕ) (Ψ : Plane → E) :
    ENNReal.ofReal ((3 : ℝ) ^ (s * i)) * avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ≤
      fracSemi s z l Ψ := by
  have h := ENNReal.le_tsum (f := fun i : ℕ => ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) *
    avgNorm 2 z l (fun x => Ψ x - cellMean z l i Ψ x) ^ 2) i
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine le_trans (le_of_eq ?_) h2
  have h3 : ENNReal.ofReal ((3 : ℝ) ^ (2 * s * i)) = ENNReal.ofReal ((3 : ℝ) ^ (s * i)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  rw [h3, ← mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [NormedSpace ℝ E] in
/-- The indicator function of the square can be dropped in all norms on the square. -/
lemma indicator_ae (z : Plane) (l : ℝ) (Ψ : Plane → E) :
    (openSquare z l).indicator Ψ =ᵐ[volume.restrict (openSquare z l)] Ψ :=
  indicator_ae_eq_restrict (isOpen_openSquare z l).measurableSet

end NormedSpace

/-! ### The dual norm -/

section Inner

variable [InnerProductSpace ℝ E]

lemma negNorm_congr (s : ℝ) {f g : Plane → E}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g) : negNorm s z l f = negNorm s z l g := by
  refine iSup_congr fun Ψ => iSup_congr fun _ => iSup_congr fun _ => ?_
  have : ⨍ x in openSquare z l, ⟪f x, Ψ x⟫ = ⨍ x in openSquare z l, ⟪g x, Ψ x⟫ :=
    average_congr (h.mono fun x hx => by simp only [hx])
  rw [this]

lemma negNorm_zero (s : ℝ) : negNorm s z l (fun _ => (0 : E)) = 0 := by
  simp [negNorm, average_eq]

lemma integrable_inner {G Ψ : Plane → E} (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) :
    Integrable (fun x => ⟪G x, Ψ x⟫) (volume.restrict (openSquare z l)) :=
  (hG.norm.integrable_mul hΨ.norm).mono' (hG.aestronglyMeasurable.inner hΨ.aestronglyMeasurable)
    (.of_forall fun _ => (norm_inner_le_norm _ _))

lemma average_add' {f g : Plane → ℝ} (hf : Integrable f (volume.restrict (openSquare z l)))
    (hg : Integrable g (volume.restrict (openSquare z l))) :
    ⨍ x in openSquare z l, (f x + g x) =
      (⨍ x in openSquare z l, f x) + ⨍ x in openSquare z l, g x := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

theorem negNorm_add_le (s : ℝ) {G H : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hH : MemLp H 2 (volume.restrict (openSquare z l))) :
    negNorm s z l (fun x => G x + H x) ≤ negNorm s z l G + negNorm s z l H := by
  refine iSup_le fun Ψ => iSup_le fun hm => iSup_le fun hΨ => ?_
  simp only [inner_add_left]
  rw [average_add' (integrable_inner hG hm) (integrable_inner hH hm)]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup_of_le Ψ (le_iSup_of_le hm (le_iSup_of_le hΨ le_rfl)))
    (le_iSup_of_le Ψ (le_iSup_of_le hm (le_iSup_of_le hΨ le_rfl))))

/-- Homogeneity, as an inequality. -/
theorem negNorm_const_smul_le (hl : 0 < l) (s c : ℝ) (G : Plane → E) :
    negNorm s z l (fun x => c • G x) ≤ ‖c‖ₑ * negNorm s z l G := by
  refine iSup_le fun Ψ => iSup_le fun hm => iSup_le fun hΨ => ?_
  have h1 : posNorm s z l (fun x => c • Ψ x) ≤ ‖c‖ₑ := by
    rw [posNorm_const_smul]; exact mul_le_of_le_one_right' hΨ
  have h2 := pairing_le hl s (G := G) (h1.trans_lt enorm_lt_top).ne
  simp only [real_inner_smul_left]
  simp only [real_inner_smul_right] at h2
  exact h2.trans ((mul_comm _ _).trans_le (mul_le_mul' h1 le_rfl))

lemma negNorm_neg (s : ℝ) (G : Plane → E) : negNorm s z l (fun x => -G x) = negNorm s z l G := by
  have key : ∀ G : Plane → E, negNorm s z l (fun x => -G x) ≤ negNorm s z l G := fun G => by
    refine iSup_le fun Ψ => iSup_le fun hm => iSup_le fun hΨ => ?_
    have h1 : posNorm s z l (fun x => -Ψ x) ≤ 1 := by
      have := posNorm_const_smul (z := z) (l := l) s (-1) Ψ
      simpa using this.trans_le (by simpa using hΨ)
    refine le_iSup_of_le (fun x => -Ψ x) (le_iSup_of_le hm.neg (le_iSup_of_le h1 (le_of_eq ?_)))
    simp only [inner_neg_left, inner_neg_right]
  exact (key G).antisymm (by simpa using key fun x => -G x)

theorem negNorm_sub_le (s : ℝ) {G H : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hH : MemLp H 2 (volume.restrict (openSquare z l))) :
    negNorm s z l (fun x => G x - H x) ≤ negNorm s z l G + negNorm s z l H := by
  have h := negNorm_add_le s hG hH.neg
  rw [show negNorm s z l (-H) = negNorm s z l H from negNorm_neg s H] at h
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using h

lemma negNorm_ne_top (hl : 0 < l) (s : ℝ) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) : negNorm s z l G ≠ ∞ :=
  ((negNorm_le_avgNorm hl s hG).trans_lt ((memLp_squareMeasure_iff hl).2 hG)).ne

lemma negNorm_le_posNorm (hl : 0 < l) (s s' : ℝ) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) : negNorm s z l G ≤ posNorm s' z l G :=
  (negNorm_le_avgNorm hl s hG).trans (avgNorm_le_posNorm s' G)

end Inner

/-! ### Functions in `H¹` and functionals on `H¹₀` -/

lemma funNorm_congr (s : ℝ) {f g : Plane → ℝ} {p q : Plane → Plane}
    (h : f =ᵐ[volume.restrict (openSquare z l)] g)
    (h' : p =ᵐ[volume.restrict (openSquare z l)] q) : funNorm s z l f p = funNorm s z l g q := by
  rw [funNorm, funNorm, avgNorm_congr h, negNorm_congr s h']

lemma funNorm_ne_top (hl : 0 < l) (s : ℝ) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) f p) : funNorm s z l f p ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨((memLp_squareMeasure_iff hl).2 h.memLp).ne,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (negNorm_ne_top hl s h.gradMemLp)⟩

lemma funNorm_const_mul_le (hl : 0 < l) (s c : ℝ) (f : Plane → ℝ) (p : Plane → Plane) :
    funNorm s z l (fun x => c * f x) (fun x => c • p x) ≤ ‖c‖ₑ * funNorm s z l f p := by
  have h := avgNorm_const_smul (z := z) (l := l) 2 c f
  simp only [smul_eq_mul] at h
  rw [funNorm, funNorm, mul_add, h, mul_left_comm]
  gcongr
  exact negNorm_const_smul_le hl s c p

end PlanarDrift.Norms
