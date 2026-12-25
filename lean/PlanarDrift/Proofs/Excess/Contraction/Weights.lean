module

public import PlanarDrift.Proofs.Excess.Contraction.Interior
public import PlanarDrift.Statements.Elliptic.NormsGrid
public import PlanarDrift.Statements.Bg.FracNorms
public import Mathlib.Analysis.Convex.Integral
import PlanarDrift.Proofs.Bg.Basic.Square

/-! The three comparisons of sums over the cells with integrals, §12.2: the energy of `v` with
the weights `ϑ(x_V)`, the energy of `H` with the averages of `∇H`, and the averages of `∇v - ∇H`.
Used for `Excess.CellPairs`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.DirichletAux (integrable_inner)

namespace PlanarDrift.Contraction

variable {z : Plane} {l t A : ℝ} {θ : Plane → ℝ}

lemma card_cells (m : ℕ) : (Fintype.card (Fin 2 → Fin (3 ^ m)) : ℝ) = 9 ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma mean_const (m : ℕ) (c : ℝ) :
    (9 ^ m : ℝ)⁻¹ * ∑ _K : Fin 2 → Fin (3 ^ m), c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

lemma mean_mono (m : ℕ) {f g : (Fin 2 → Fin (3 ^ m)) → ℝ} (h : ∀ K, f K ≤ g K) :
    (9 ^ m : ℝ)⁻¹ * ∑ K, f K ≤ (9 ^ m : ℝ)⁻¹ * ∑ K, g K :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ => h K) (by positivity)

lemma average_cells_real (hC : Bg.Cells.Stmt) (hl : 0 < l) (m : ℕ) {f : Plane → ℝ}
    (hf : IntegrableOn f (openSquare z l)) :
    ⨍ x in openSquare z l, f x = (9 ^ m : ℝ)⁻¹ * ∑ K, ⨍ x in cell z l m K, f x :=
  average_cells hC hl m hf

lemma integrableOn_cutoff_mul (h : IsCellCutoff z l t A θ) {f : Plane → ℝ} {U : Set Plane}
    (hf : IntegrableOn f U) : IntegrableOn (fun x => θ x * f x) U :=
  Integrable.bdd_mul hf h.isTest.continuous.aestronglyMeasurable (c := 1) (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.mem_Icc x).1]; exact (h.mem_Icc x).2)

/-- The oscillation of `ϑ` in a cell. -/
lemma cutoff_cell (hl : 0 < l) (ht : 0 < t) (h : IsCellCutoff z l t A θ) (m : ℕ)
    (K : Fin 2 → Fin (3 ^ m)) {x : Plane} (hx : x ∈ cell z l m K) :
    |θ x - θ (subCentre z l (3 ^ m) K)| ≤ A * ((3 : ℝ) ^ m)⁻¹ / t := by
  have hA := Cutoff.const_nonneg hl ht h
  refine (Cutoff.sub_le h _ _).trans ?_
  have := Basic.norm_sub_le_of_mem hx
  calc A / (t * l) * ‖x - subCentre z l (3 ^ m) K‖ ≤ A / (t * l) * (l / 3 ^ m) := by gcongr
    _ = _ := by field_simp

/-- §12.2: the energy of `v`, with the weights `ϑ(x_V)` in place of `ϑ`. -/
lemma weighted_energy_le (hC : Bg.Cells.Stmt) (hl : 0 < l) (ht : 0 < t)
    (h : IsCellCutoff z l t A θ) (m : ℕ) {f : Plane → ℝ} (hf : IntegrableOn f (openSquare z l))
    (hf0 : ∀ᵐ x ∂volume.restrict (openSquare z l), 0 ≤ f x) :
    (9 ^ m : ℝ)⁻¹ * ∑ K, θ (subCentre z l (3 ^ m) K) * ⨍ x in cell z l m K, f x ≤
      (⨍ x in openSquare z l, θ x * f x) +
        A * ((3 : ℝ) ^ m)⁻¹ / t * ⨍ x in openSquare z l, f x := by
  have hθf := integrableOn_cutoff_mul h hf
  have hs : IntegrableOn (fun x => θ x * f x + A * ((3 : ℝ) ^ m)⁻¹ / t * f x) (openSquare z l) :=
    hθf.add (hf.const_mul _)
  rw [← average_mul, ← average_add hθf (hf.const_mul _), average_cells_real hC hl m hs]
  refine mean_mono m fun K => ?_
  have hsub := cell_subset hC hl m K (z := z)
  rw [← average_mul]
  refine average_mono ((hf.mono_set hsub).const_mul _) (hs.mono_set hsub) ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hf0,
    ae_restrict_mem (Norms.isOpen_openSquare _ _).measurableSet] with x hx hxK
  have := (abs_le.1 (cutoff_cell hl ht h m K hxK)).1
  nlinarith

/-- §12.2: the energy of `H`, with `ϑ(x_V)` in place of `ϑ` and with the averages of `∇H`. -/
lemma harmonic_energy_le (hC : Bg.Cells.Stmt) (hl : 0 < l) (ht : t ∈ Ioc (0 : ℝ) 1)
    (h : IsCellCutoff z l t A θ) (m : ℕ) (hm : ((3 : ℝ) ^ m)⁻¹ ≤ t) {DH g : Plane → Plane}
    (hD : MemLp DH 2 (volume.restrict (openSquare z l))) {B : ℝ} (hB : 0 < B)
    (hg : g =ᵐ[volume.restrict (openSquare z ((1 - t) * l))] DH)
    (hg1 : ∀ x ∈ openSquare z ((1 - t) * l), ‖g x‖ ≤ B / t ^ 2)
    (hg2 : ∀ x ∈ openSquare z ((1 - t) * l), ∀ y ∈ openSquare z ((1 - t) * l),
      ‖g x - g y‖ ≤ B / (t ^ 3 * l) * ‖x - y‖) :
    ⨍ x in openSquare z l, θ x * ‖DH x‖ ^ 2 ≤
      (9 ^ m : ℝ)⁻¹ * ∑ K, θ (subCentre z l (3 ^ m) K) * ‖⨍ x in cell z l m K, DH x‖ ^ 2 +
        (A + 4) * B ^ 2 * ((3 : ℝ) ^ m)⁻¹ / t ^ 5 := by
  have ht0 := ht.1
  have hA := Cutoff.const_nonneg hl ht0 h
  set δ : ℝ := ((3 : ℝ) ^ m)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hDi : IntegrableOn DH (openSquare z l) := hD.integrable one_le_two
  have hi : IntegrableOn (fun x => ‖DH x‖ ^ 2) (openSquare z l) := by
    refine (integrable_inner hD hD).congr (.of_forall fun x => ?_)
    exact real_inner_self_eq_norm_sq _
  have hθi := integrableOn_cutoff_mul h hi
  rw [average_cells_real hC hl m hθi, ← mean_const m ((A + 4) * B ^ 2 * δ / t ^ 5), ← mul_add,
    ← Finset.sum_add_distrib]
  refine mean_mono m fun K => ?_
  have hsub := cell_subset hC hl m K (z := z)
  set c := subCentre z l (3 ^ m) K with hc
  set q := ⨍ x in cell z l m K, DH x with hq
  have hs : 0 < l / 3 ^ m := by positivity
  have hVo : MeasurableSet (openSquare z ((1 - t) * l)) :=
    (Norms.isOpen_openSquare _ _).measurableSet
  have hg' : ∀ᵐ x, x ∈ openSquare z ((1 - t) * l) → g x = DH x :=
    (ae_restrict_iff' hVo).1 hg
  have e1 : (A + 4) * B ^ 2 * δ / t ^ 5 =
      A * δ / t * (B / t ^ 2) ^ 2 + 2 * B * δ / t ^ 3 * (2 * (B / t ^ 2)) := by
    field_simp; ring
  -- the pointwise bound
  have key : ∀ᵐ x ∂volume.restrict (cell z l m K),
      θ x * ‖DH x‖ ^ 2 ≤ θ c * ‖q‖ ^ 2 + (A + 4) * B ^ 2 * δ / t ^ 5 := by
    have hKV : θ c ≠ 0 → cell z l m K ⊆ openSquare z ((1 - t) * l) := fun h0 x hx i => by
      have h1 := h.support c h0 i
      have h2 : |x i - c i| < l / 3 ^ m / 2 := hx i
      have h3 := abs_add_le (x i - c i) (c i - z i)
      rw [sub_add_sub_cancel] at h3
      have h4 : l / 3 ^ m ≤ t * l := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hm hl.le
      linarith
    filter_upwards [ae_restrict_of_ae hg',
      ae_restrict_mem (Norms.isOpen_openSquare _ _).measurableSet] with x hx hxK
    have hosc := (abs_le.1 (cutoff_cell hl ht0 h m K hxK)).2
    have hθc := (h.mem_Icc c).1
    have hθc1 := (h.mem_Icc c).2
    have hB2 : 0 < B / t ^ 2 := by positivity
    by_cases hxV : x ∈ openSquare z ((1 - t) * l)
    · have hD1 : ‖DH x‖ ≤ B / t ^ 2 := by rw [← hx hxV]; exact hg1 x hxV
      have hD2 : ‖DH x‖ ^ 2 ≤ (B / t ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD1 2
      have s1 : (θ x - θ c) * ‖DH x‖ ^ 2 ≤ A * δ / t * (B / t ^ 2) ^ 2 :=
        mul_le_mul hosc hD2 (sq_nonneg _) (by positivity)
      have s2 : θ c * (‖DH x‖ ^ 2 - ‖q‖ ^ 2) ≤ 2 * B * δ / t ^ 3 * (2 * (B / t ^ 2)) := by
        have hr : 0 ≤ 2 * B * δ / t ^ 3 * (2 * (B / t ^ 2)) := by positivity
        by_cases h0 : θ c = 0
        · rw [h0, zero_mul]; exact hr
        have hsubV := hKV h0
        have hqg : q = ⨍ y in cell z l m K, g y := by
          refine setAverage_congr_fun (Norms.isOpen_openSquare _ _).measurableSet ?_
          exact hg'.mono fun y hy hyK => (hy (hsubV hyK)).symm
        have hgi : IntegrableOn g (cell z l m K) := by
          refine (hDi.mono_set hsub).congr ?_
          exact (ae_restrict_iff' (Norms.isOpen_openSquare _ _).measurableSet).2
            (hg'.mono fun y hy hyK => (hy (hsubV hyK)).symm)
        have mem : ∀ (w : Plane) (r : ℝ), (∀ y ∈ cell z l m K, ‖g y - w‖ ≤ r) → ‖q - w‖ ≤ r := by
          intro w r hw
          rw [hqg, ← mem_closedBall_iff_norm]
          refine (convex_closedBall w r).set_average_mem Metric.isClosed_closedBall
            (Spaces.volume_openSquare_ne_zero _ hs) (Spaces.volume_openSquare_ne_top _ _) ?_ hgi
          exact (ae_restrict_iff' (Norms.isOpen_openSquare _ _).measurableSet).2
            (.of_forall fun y hy => mem_closedBall_iff_norm.2 (hw y hy))
        have q1 : ‖q‖ ≤ B / t ^ 2 := by
          simpa using mem 0 (B / t ^ 2) fun y hy => by simpa using hg1 y (hsubV hy)
        have q2 : ‖q - g x‖ ≤ 2 * B * δ / t ^ 3 := mem _ _ fun y hy => by
          refine (hg2 y (hsubV hy) x hxV).trans ?_
          have h1 : ‖y - x‖ ≤ 2 * (l * δ) := by
            have h1 := Basic.norm_sub_le_of_mem hy
            have h2 := Basic.norm_sub_le_of_mem hxK
            have h3 := norm_sub_le_norm_sub_add_norm_sub y c x
            rw [norm_sub_rev c x] at h3
            rw [hδ, ← div_eq_mul_inv]
            linarith
          calc B / (t ^ 3 * l) * ‖y - x‖ ≤ B / (t ^ 3 * l) * (2 * (l * δ)) := by gcongr
            _ = _ := by field_simp
        have q3 : ‖DH x‖ - ‖q‖ ≤ 2 * B * δ / t ^ 3 := by
          rw [← hx hxV]
          refine (norm_sub_norm_le _ _).trans ?_
          rwa [norm_sub_rev]
        have q4 : ‖DH x‖ ^ 2 - ‖q‖ ^ 2 ≤ 2 * B * δ / t ^ 3 * (2 * (B / t ^ 2)) := by
          rw [sq_sub_sq, mul_comm]
          exact mul_le_mul q3 (by linarith) (by positivity) (by positivity)
        rcases le_total 0 (‖DH x‖ ^ 2 - ‖q‖ ^ 2) with h5 | h5
        · exact (mul_le_of_le_one_left h5 hθc1).trans q4
        · exact (mul_nonpos_of_nonneg_of_nonpos hθc h5).trans hr
      rw [e1]
      linarith
    · have hx0 : θ x = 0 := by
        by_contra h0
        refine hxV fun i => (h.support x h0 i).trans_le ?_
        nlinarith
      rw [hx0, zero_mul]
      positivity
  refine (average_mono (hθi.mono_set hsub) (integrableOn_const ?_) key).trans ?_
  · exact Spaces.volume_openSquare_ne_top _ _
  · exact (average_const _ hs _).le

/-- §12.2: the averages of a field over the cells, by its norm of order `-1/10`. -/
lemma exists_mean_sq_le (hD : Bg.FracDuality.Stmt) (hM : TK.CellMeanNorm.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (m : ℕ) (r : Plane → Plane) (b : ℝ),
      MemLp r 2 (volume.restrict (openSquare z l)) → 0 ≤ b →
      negNorm (1 / 10) z l r ≤ ENNReal.ofReal b →
      (9 ^ m : ℝ)⁻¹ * ∑ K, ‖⨍ x in cell z l m K, r x‖ ^ 2 ≤
        (C * (3 : ℝ) ^ ((m : ℝ) / 10) * b) ^ 2 := by
  obtain ⟨C, HC⟩ := hD Plane (1 / 10) (by norm_num) (by norm_num)
  refine ⟨|C| + 1, by positivity, fun z l hl m r b hr hb hn => ?_⟩
  have h1 : avgNorm 2 z l (cellMean z l m r) ≤
      ENNReal.ofReal ((|C| + 1) * (3 : ℝ) ^ ((m : ℝ) / 10) * b) := by
    refine ((HC z l r hl hr).2 m).trans ?_
    rw [ENNReal.ofReal_mul (p := (|C| + 1) * (3 : ℝ) ^ ((m : ℝ) / 10)) (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hn
    rw [show (1 / 10 : ℝ) * m = m / 10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  have h2 := pow_le_pow_left₀ zero_le h1 2
  rw [hM Plane z l hl m r, ← ENNReal.ofReal_pow (by positivity)] at h2
  have h3 : ENNReal.ofReal ((9 : ℝ) ^ m)⁻¹ * ∑ K, ‖⨍ x in cell z l m K, r x‖ₑ ^ 2 =
      ENNReal.ofReal ((9 ^ m : ℝ)⁻¹ * ∑ K, ‖⨍ x in cell z l m K, r x‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun K _ => by positivity]
    refine congrArg _ (Finset.sum_congr rfl fun K _ => ?_)
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

end PlanarDrift.Contraction
