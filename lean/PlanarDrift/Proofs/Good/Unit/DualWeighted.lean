module

public import PlanarDrift.Statements.Good.DirichletUnit
public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Good.Dirichlet.Weight
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Target `Good.DualWeighted`: the dual problem for the weight `dist^{-5/4}` in Section 13,
§13.3. The solution is that of `Bg.Dirichlet` with the source `g₀ dist^{-5/4}` cut off at
`dist > τ`. The energy in the boundary layers is `Bg.LipLayerStrong` with `s = 5/4`, and that of
the function is `Bg.LipH10Layer`; the weighted bounds are sums over the dyadic layers. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DualWeighted

/-- A bound `t^θ` in all boundary layers gives a bound with the weight `dist^{-s}`, `s < θ`. -/
lemma exists_weighted_sum {s θ : ℝ} (hs : 0 ≤ s) (hsθ : s < θ) : ∃ C : ℝ, 0 < C ∧
    ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → U ⊆ openSquare 0 1 →
    ∀ (a : Plane → ℝ≥0∞) (K : ℝ≥0∞), AEMeasurable a (volume.restrict U) →
    (∀ t : ℝ, 0 < t → t ≤ 2 → ∫⁻ x in Lip.layer U t, a x ≤ K * ENNReal.ofReal (t ^ θ)) →
    ∫⁻ x in U, ENNReal.ofReal (infDist x Uᶜ ^ (-s)) * a x ≤ ENNReal.ofReal C * K := by
  set q : ℝ := 2 ^ (-(θ - s)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum := (summable_geometric_of_lt_one hq0.le hq1).mul_left ((2 : ℝ) ^ (s + θ))
  refine ⟨∑' k : ℕ, 2 ^ (s + θ) * q ^ k, ?_, fun U hUo hb hU a K ha h => ?_⟩
  · exact hsum.tsum_pos (fun k => by positivity) 0 (by positivity)
  have hm := fun τ => (Lip.isOpen_layer hUo τ).measurableSet
  have hpt : ∀ x ∈ U, ENNReal.ofReal (infDist x Uᶜ ^ (-s)) * a x ≤
      ∑' k : ℕ, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
        (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-s)) * a x) x := by
    intro x hx
    have hx0 := WDir.infDist_pos hUo hb hx
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one hx0 (WDir.infDist_le_one hU hx)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine le_trans ?_ (ENNReal.le_tsum k)
    have h3 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [indicator_of_mem (show x ∈ Lip.layer U (2 * (1 / 2) ^ k) from ⟨hx, by linarith⟩)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1.le (by linarith))) le_rfl
  have hid : ∀ k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) ^ (-s) * (2 * (1 / 2) ^ k) ^ θ =
      2 ^ (s + θ) * q ^ k := fun k => by
    have e : ∀ n : ℕ, (1 / 2 : ℝ) ^ n = 2 ^ (-(n : ℝ)) := fun n => by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have e' : (2 : ℝ) * 2 ^ (-(k : ℝ)) = 2 ^ (1 - (k : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e, e, e', hq, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hbd : ∀ k : ℕ, ∫⁻ x in U, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
      (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-s)) * a x) x ≤
      ENNReal.ofReal (2 ^ (s + θ) * q ^ k) * K := fun k => by
    rw [lintegral_indicator (hm _), Measure.restrict_restrict (hm _),
      inter_eq_left.2 (sep_subset _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have h3' : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_mul' le_rfl (h _ (by positivity) (by linarith))).trans (le_of_eq ?_)
    rw [mul_left_comm, mul_comm K, ← ENNReal.ofReal_mul (by positivity), hid]
  calc _ ≤ ∫⁻ x in U, ∑' k : ℕ, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
          (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-s)) * a x) x :=
        setLIntegral_mono' hUo.measurableSet hpt
    _ = ∑' k : ℕ, ∫⁻ x in U, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
          (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-s)) * a x) x :=
        lintegral_tsum fun k => (ha.const_mul _).indicator (hm _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ (s + θ) * q ^ k) * K := ENNReal.tsum_le_tsum hbd
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
        (fun k => by positivity) hsum]

/-- The weighted bound for the square of the norm of a function in `L²(U)`, from the bounds of
its integrals in the boundary layers. -/
lemma exists_weighted_norm {s θ : ℝ} (hs : 0 ≤ s) (hsθ : s < θ) : ∃ C : ℝ, 0 < C ∧
    ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → U ⊆ openSquare 0 1 →
    ∀ (E : Type) [NormedAddCommGroup E] (f : Plane → E) (M : ℝ), 0 ≤ M →
    MemLp f 2 (volume.restrict U) →
    (∀ t : ℝ, 0 < t → ∫ x in Lip.layer U t, ‖f x‖ ^ 2 ≤ M * t ^ θ) →
    ∫⁻ x in U, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Uᶜ ^ (-s)) ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_sum hs hsθ
  refine ⟨C, hC, fun U hUo hb hU E _ f M hM hf hl => ?_⟩
  simp only [mul_comm (‖f _‖ₑ ^ 2)]
  rw [ENNReal.ofReal_mul hC.le]
  refine h U hUo hb hU (fun x => ‖f x‖ₑ ^ 2) _ (hf.aestronglyMeasurable.enorm.pow_const 2)
    fun t ht _ => ?_
  have e : ∫⁻ x in Lip.layer U t, ‖f x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x in Lip.layer U t, ‖f x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((hf.integrable_norm_pow (by norm_num)).mono_measure
      (Measure.restrict_mono_set volume (sep_subset _ _))) (.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hl t ht)

end PlanarDrift.DualWeighted

namespace PlanarDrift

/-- `Good.DualWeighted` (§13.3), from `Bg.LipLayerStrong`. -/
theorem Good.DualWeighted.proof_of (hS : Bg.LipLayerStrong.Stmt) : Good.DualWeighted.Stmt := by
  intro U hL hU
  have hUo := hL.isOpen
  have hb := hL.isBounded
  obtain ⟨C₁, hC₁⟩ := hS U hL (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := Bg.LipH10Layer.proof U hL
  obtain ⟨L₁, hL₁, hW₁⟩ := DualWeighted.exists_weighted_norm (s := 1 / 24) (θ := 3 / 8)
    (by norm_num) (by norm_num)
  obtain ⟨L₂, hL₂, hW₂⟩ := DualWeighted.exists_weighted_norm (s := 1 / 24) (θ := 2)
    (by norm_num) (by norm_num)
  set D₁ := max C₁ 0 with hD₁
  set D₂ := max C₂ 0 with hD₂
  have hD₁0 : 0 ≤ D₁ := le_max_right _ _
  have hD₂0 : 0 ≤ D₂ := le_max_right _ _
  set E : ℝ := D₁ * 2 ^ (3 / 8 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set F : ℝ := D₂ * 2 ^ 2 * E with hF
  have hF0 : 0 ≤ F := by positivity
  set K : ℝ := E + F + L₁ * D₁ + L₂ * (D₂ * E) + 1 with hK
  have h1 : 0 ≤ L₁ * D₁ := by positivity
  have h2 : 0 ≤ L₂ * (D₂ * E) := by positivity
  refine ⟨K, by positivity, fun g₀ τ A hg₀ hτ hA => ?_⟩
  set T : Set Plane := {x | τ < infDist x Uᶜ} with hT
  have hTm : MeasurableSet T :=
    (isOpen_lt continuous_const (continuous_infDist_pt _)).measurableSet
  set g : Plane → ℝ := T.indicator g₀ with hg
  set q : Plane → ℝ := fun x => g x * infDist x Uᶜ ^ (-(5 / 4) : ℝ) with hq
  have hgm : AEStronglyMeasurable g (volume.restrict U) := hg₀.aestronglyMeasurable.indicator hTm
  have hdm : ∀ r : ℝ, AEStronglyMeasurable (fun x => infDist x Uᶜ ^ r) (volume.restrict U) :=
    fun r => ((continuous_infDist_pt _).measurable.pow_const _).aestronglyMeasurable
  have hd0 : ∀ (x : Plane) (r : ℝ), 0 ≤ infDist x Uᶜ ^ r :=
    fun x r => Real.rpow_nonneg infDist_nonneg _
  have hdτ : ∀ x ∈ T, infDist x Uᶜ ^ (-(5 / 4) : ℝ) ≤ τ ^ (-(5 / 4) : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_nonpos hτ (le_of_lt hx) (by norm_num)
  have hqm : MemLp q 2 (volume.restrict U) := by
    refine hg₀.of_le_mul (c := τ ^ (-(5 / 4) : ℝ)) (hgm.mul (hdm _)) (.of_forall fun x => ?_)
    by_cases hx : x ∈ T
    · simp only [hq, hg, indicator_of_mem hx]
      rw [norm_mul, Real.norm_of_nonneg (hd0 _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdτ x hx) (norm_nonneg _)
    · simp only [hq, hg, indicator_of_notMem hx, zero_mul, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hτ.le _) (norm_nonneg _)
  have hsq : (fun x => g x ^ 2 * infDist x Uᶜ ^ (-(5 / 4) : ℝ)) =
      T.indicator fun x => g₀ x ^ 2 * infDist x Uᶜ ^ (-(5 / 4) : ℝ) := by
    funext x
    by_cases hx : x ∈ T
    · simp only [hg, indicator_of_mem hx]
    · simp [hg, indicator_of_notMem hx]
  have hgi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-(5 / 4) : ℝ)) U := by
    refine (hg₀.integrable_sq.const_mul (τ ^ (-(5 / 4) : ℝ))).mono'
      ((hgm.pow 2).mul (hdm _)) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hd0 _ _)), congrFun hsq x]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdτ x hx) (sq_nonneg _)
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (Real.rpow_nonneg hτ.le _) (sq_nonneg _)
  have hAg : ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-(5 / 4) : ℝ) = A := by
    rw [hsq, setIntegral_indicator hTm, hA]
    rfl
  have hA0 : 0 ≤ A := by
    rw [← hAg]
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hd0 _ _)
  have hc : IsCoeff U (1 : Plane → ℝ) 0 :=
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos,
      .of_forall fun x => by simp⟩
  obtain ⟨ψ, s, -, hψ, hsol, -⟩ := Bg.Dirichlet.proof U 1 0 0 hUo hb hc le_rfl 0 0
    IsH1.zero 0 q MemLp.zero hqm
  simp only [Pi.zero_apply, sub_zero] at hψ
  have heq : IsWeakSol U 1 0 0 q s := by simpa only [zero_mul, sub_zero] using hsol
  have hall : ∀ w r, IsH10 U w r → ∫ x in U, ⟪s x, r x⟫ = ∫ x in U, q x * w x := by
    intro w r hw
    have h := Bg.WeakSolH10.proof U 1 0 0 s q hUo hc MemLp.zero hqm hψ.gradMemLp heq w r hw
    simpa [flux] using h
  have hlay := hC₁ g ψ s hgm hgi hψ fun φ hφ => by
    have h := heq φ hφ
    simpa [flux, q] using h
  rw [hAg] at hlay
  have hlay' : ∀ t : ℝ, 0 < t → ∫ x in Lip.layer U t, ‖s x‖ ^ 2 ≤ D₁ * A * t ^ (3 / 8 : ℝ) := by
    intro t ht
    have h := hlay t ht
    rw [show (1 : ℝ) - 5 / 4 / 2 = 3 / 8 by norm_num] at h
    refine h.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0)
      (Real.rpow_nonneg ht.le _)
  have h2U : Lip.layer U 2 = U := sep_eq_self_iff_mem_true.2 fun x hx =>
    (WDir.infDist_le_one hU hx).trans_lt (by norm_num)
  have hgrad : ∫ x in U, ‖s x‖ ^ 2 ≤ E * A := by
    have h := hlay' 2 (by norm_num)
    rw [h2U] at h
    exact h.trans (le_of_eq (by rw [hE]; ring))
  have hgrad0 : 0 ≤ ∫ x in U, ‖s x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hfun : ∀ t : ℝ, 0 < t → ∫ x in Lip.layer U t, ‖ψ x‖ ^ 2 ≤ D₂ * (E * A) * t ^ (2 : ℝ) := by
    intro t ht
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    refine (hC₂ ψ s hψ t ht).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) hgrad hgrad0 hD₂0) (sq_nonneg t)
  have hfunU : ∫ x in U, ψ x ^ 2 ≤ F * A := by
    have h := hfun 2 (by norm_num)
    rw [h2U] at h
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two] at h
    exact h.trans (le_of_eq (by rw [hF]; ring))
  refine ⟨ψ, s, hψ, fun w r hw => ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun x => q x * w x) =
        T.indicator fun x => g₀ x * infDist x Uᶜ ^ (-(5 / 4) : ℝ) * w x := by
      funext x
      by_cases hx : x ∈ T
      · simp only [hq, hg, indicator_of_mem hx]
      · simp [hq, hg, indicator_of_notMem hx]
    rw [hall w r hw, e, setIntegral_indicator hTm]
    rfl
  · exact hgrad.trans (mul_le_mul_of_nonneg_right (by linarith) hA0)
  · exact hfunU.trans (mul_le_mul_of_nonneg_right (by linarith) hA0)
  · refine (hW₁ U hUo hb hU Plane s (D₁ * A) (by positivity) hψ.gradMemLp hlay').trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hA0
  · refine (hW₂ U hUo hb hU ℝ ψ (D₂ * (E * A)) (by positivity) hψ.memLp hfun).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [show L₂ * (D₂ * (E * A)) = L₂ * (D₂ * E) * A by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hA0

end PlanarDrift
