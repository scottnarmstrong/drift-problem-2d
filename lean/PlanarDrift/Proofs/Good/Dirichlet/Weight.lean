module

public import PlanarDrift.Proofs.Good.Dirichlet.PosLocal
public import PlanarDrift.Proofs.Bg.Lipschitz.Layer
public import PlanarDrift.Proofs.Bg.Lipschitz.H1Layer
public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet

/-! Tools for Proposition 4.6 (§8.2): the norm of `L²(U)` with the weight
`dist^{-1/48}`, for functions in `H¹(U)`, in `H¹₀(U)` and for the gradient of the solution of the
dual problem `-Δψ = w dist^{-1/24}`. From the bounds in the boundary layer, `Bg.LipLayer`,
`Bg.LipH1Layer`, `Bg.LipH10Layer`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WDir

variable {U : Set Plane}

/-! ### The distance in a subset of the unit square -/

lemma infDist_le_one (hU : U ⊆ openSquare 0 1) {x : Plane} (hx : x ∈ U) : infDist x Uᶜ ≤ 1 := by
  have h1 : x + EuclideanSpace.single 0 1 ∈ Uᶜ := fun h => by
    have a := abs_lt.1 (hU hx 0)
    have b := abs_lt.1 (hU h 0)
    simp only [PiLp.add_apply, PiLp.single_apply, PiLp.zero_apply, ite_true] at a b
    linarith [a.1, b.2]
  refine (infDist_le_dist_of_mem h1).trans (le_of_eq ?_)
  simp [dist_eq_norm]

lemma infDist_pos (hUo : IsOpen U) (hb : Bornology.IsBounded U) {x : Plane} (hx : x ∈ U) :
    0 < infDist x Uᶜ :=
  (hUo.isClosed_compl.notMem_iff_infDist_pos (Lip.compl_nonempty hb)).1 fun hc => hc hx

/-- The distance to the complement, with values in `[0,∞]`. -/
@[expose] noncomputable def ds (U : Set Plane) (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (infDist x Uᶜ)

lemma measurable_ds (U : Set Plane) : Measurable (ds U) :=
  (continuous_infDist_pt _).measurable.ennreal_ofReal

variable (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1)

include hU in
lemma isBounded_of_sub : Bornology.IsBounded U := (Spaces.isBounded_openSquare _ _).subset hU

include hUo hU in
lemma one_le_wt {x : Plane} (hx : x ∈ U) : 1 ≤ wt U x :=
  ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (infDist_pos hUo (isBounded_of_sub hU) hx) (infDist_le_one hU hx) (by norm_num))

include hUo hU in
lemma ds_mul_wt_sq_le {x : Plane} (hx : x ∈ U) : ds U x * wt U x ^ 2 ≤ 1 := by
  have h0 := infDist_pos hUo (isBounded_of_sub hU) hx
  rw [wt_sq, ds, ← ENNReal.ofReal_mul h0.le]
  refine ENNReal.ofReal_le_one.2 ?_
  nth_rewrite 1 [← Real.rpow_one (infDist x Uᶜ)]
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_one h0.le (infDist_le_one hU hx) (by norm_num)

include hUo hU in
lemma wt_mul_ds_le {x : Plane} (hx : x ∈ U) : wt U x * ds U x ≤ 1 :=
  le_trans (by
    rw [mul_comm]
    exact mul_le_mul' le_rfl (by
      rw [sq]; exact le_mul_of_one_le_left' (one_le_wt hUo hU hx))) (ds_mul_wt_sq_le hUo hU hx)

/-! ### From the layers to the weight -/

/-- One layer for each power of two. -/
lemma exists_layer_sum : ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 →
    ∀ (a : Plane → ℝ≥0∞) (K : ℝ≥0∞), AEMeasurable a (volume.restrict U) →
    (∀ t : ℝ, 0 < t → t ≤ 2 →
      ∫⁻ x in Lip.layer U t, a x ^ 2 ≤ K * ENNReal.ofReal (t ^ (1 / 2 : ℝ))) →
    ∫⁻ x in U, (wt U x * a x) ^ 2 ≤ ENNReal.ofReal C * K := by
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hsum := (summable_geometric_of_lt_one hq0 hq1).mul_left 4
  refine ⟨∑' k : ℕ, 4 * q ^ k, ?_, fun U hUo hU a K ha h => ?_⟩
  · refine hsum.tsum_pos (fun k => by positivity) 0 (by norm_num)
  have hm := fun τ => (Lip.isOpen_layer hUo τ).measurableSet
  have hpt : ∀ x ∈ U, (wt U x * a x) ^ 2 ≤ ∑' k : ℕ, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
      (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-(1 / 24) : ℝ)) * a x ^ 2) x := by
    intro x hx
    have hx0 := infDist_pos hUo (isBounded_of_sub hU) hx
    obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one hx0 (infDist_le_one hU hx)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine le_trans ?_ (ENNReal.le_tsum k)
    have h3 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [indicator_of_mem (show x ∈ Lip.layer U (2 * (1 / 2) ^ k) from ⟨hx, by linarith⟩), mul_pow,
      wt_sq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1.le (by norm_num))) le_rfl
  have hbd : ∀ k : ℕ, ∫⁻ x in U, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
      (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-(1 / 24) : ℝ)) * a x ^ 2) x ≤
      ENNReal.ofReal (4 * q ^ k) * K := fun k => by
    rw [lintegral_indicator (hm _), Measure.restrict_restrict (hm _),
      inter_eq_left.2 (sep_subset _ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have h3' : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_mul' le_rfl (h _ (by positivity) (by linarith))).trans ?_
    rw [mul_left_comm, mul_comm K, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have e1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(1 / 24) : ℝ) ≤ 2 * ((1 / 2) ^ k) ^ (-(1 / 24) : ℝ) := by
      rw [pow_succ, Real.mul_rpow h3.le (by norm_num), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ))
        (show (1 / 24 : ℝ) ≤ 1 by norm_num)
    have e2 : (2 * (1 / 2 : ℝ) ^ k) ^ (1 / 2 : ℝ) ≤ 2 * ((1 / 2) ^ k) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) h3.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ))
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have e3 : ((1 / 2 : ℝ) ^ k) ^ (-(1 / 24) : ℝ) * ((1 / 2) ^ k) ^ (1 / 2 : ℝ) ≤ q ^ k := by
      rw [← Real.rpow_add h3, hq, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h3 h3' (by norm_num)
    calc _ ≤ (2 * ((1 / 2 : ℝ) ^ k) ^ (-(1 / 24) : ℝ)) * (2 * ((1 / 2) ^ k) ^ (1 / 2 : ℝ)) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 4 * (((1 / 2 : ℝ) ^ k) ^ (-(1 / 24) : ℝ) * ((1 / 2) ^ k) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∫⁻ x in U, ∑' k : ℕ, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
          (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-(1 / 24) : ℝ)) * a x ^ 2) x :=
        setLIntegral_mono' hUo.measurableSet hpt
    _ = ∑' k : ℕ, ∫⁻ x in U, (Lip.layer U (2 * (1 / 2) ^ k)).indicator
          (fun x => ENNReal.ofReal (((1 / 2) ^ (k + 1)) ^ (-(1 / 24) : ℝ)) * a x ^ 2) x :=
        lintegral_tsum fun k => ((ha.pow_const 2).const_mul _).indicator (hm _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * q ^ k) * K := ENNReal.tsum_le_tsum hbd
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
        (fun k => by positivity) hsum]

lemma le_two_mul_rpow {t θ : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (h1 : 1 / 2 ≤ θ) (h2 : θ ≤ 1) :
    t ^ θ ≤ 2 * t ^ (1 / 2 : ℝ) := by
  have e : t ^ θ = t ^ (θ - 1 / 2) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow ht.le ht2 (by linarith)).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ))
    (show θ - 1 / 2 ≤ 1 by linarith)

/-- The same for the norm in `L²` of a field and a power `t^θ` with `1/2 ≤ θ ≤ 1`. -/
lemma exists_weight : ∃ C : ℝ, 0 < C ∧ ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 →
    ∀ (E : Type) [NormedAddCommGroup E] (f : Plane → E) (θ K : ℝ), 1 / 2 ≤ θ → θ ≤ 1 → 0 ≤ K →
    MemLp f 2 (volume.restrict U) →
    (∀ t : ℝ, 0 < t → ∫ x in Lip.layer U t, ‖f x‖ ^ 2 ≤ K ^ 2 * t ^ θ) →
    l2 U (fun x => wt U x * ‖f x‖ₑ) ≤ ENNReal.ofReal (C * K) := by
  obtain ⟨C, hC, h⟩ := exists_layer_sum
  refine ⟨√(2 * C), by positivity, fun U hUo hU E _ f θ K hθ hθ1 hK hf hl => ?_⟩
  refine NormsGrid.le_of_sq_le ?_
  rw [l2_sq]
  refine (h U hUo hU (fun x => ‖f x‖ₑ) (ENNReal.ofReal (2 * K ^ 2)) hf.aestronglyMeasurable.enorm
    fun t ht ht2 => ?_).trans (le_of_eq ?_)
  · have e : ∫⁻ x in Lip.layer U t, ‖f x‖ₑ ^ 2 =
        ENNReal.ofReal (∫ x in Lip.layer U t, ‖f x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((hf.integrable_norm_pow (by norm_num)).mono_measure
        (Measure.restrict_mono_set volume (sep_subset _ _))) (.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hl t ht).trans ?_)
    calc _ ≤ K ^ 2 * (2 * t ^ (1 / 2 : ℝ)) := by gcongr; exact le_two_mul_rpow ht ht2 hθ hθ1
      _ = _ := by ring
  · rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    ring

/-- Functions in `H¹(U)`. -/
lemma exists_weight_h1 (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : Plane → ℝ) (p : Plane → Plane), IsH1 U g p →
    l2 U (fun x => wt U x * ‖g x‖ₑ) ≤ ENNReal.ofReal C *
      (l2 U (fun x => ‖g x‖ₑ) + l2 U (fun x => ‖p x‖ₑ)) := by
  obtain ⟨C, hC, h⟩ := exists_weight
  obtain ⟨K, hK⟩ := Bg.LipH1Layer.proof U hL
  refine ⟨C * √(max K 1), by positivity, fun g p hg => ?_⟩
  set A := √(∫ x in U, ‖g x‖ ^ 2) with hA
  set B := √(∫ x in U, ‖p x‖ ^ 2) with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ x in U, g x ^ 2 := by
    rw [hA, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hB2 : B ^ 2 = ∫ x in U, ‖p x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have h1 := h U hL.isOpen hU ℝ g 1 (√(max K 1) * (A + B)) (by norm_num) le_rfl (by positivity)
    hg.memLp fun t ht => by
      simp only [Real.norm_eq_abs, sq_abs, Real.rpow_one]
      refine (hK g p hg t ht).trans ?_
      rw [integral_add hg.memLp.integrable_sq (hg.gradMemLp.integrable_norm_pow (by norm_num)),
        ← hA2, ← hB2, mul_pow,
        Real.sq_sqrt (show 0 ≤ max K 1 by positivity)]
      have : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
      calc K * t * (A ^ 2 + B ^ 2) ≤ max K 1 * t * (A + B) ^ 2 := by
            gcongr; exact le_max_left _ _
        _ = _ := by ring
  rw [l2_enorm_eq hg.memLp, l2_enorm_eq hg.gradMemLp, ← ENNReal.ofReal_add hA0 hB0,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact h1

/-- Functions in `H¹₀(U)`. -/
lemma exists_weight_h10 (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
    l2 U (fun x => wt U x * ‖v x‖ₑ) ≤ ENNReal.ofReal C * l2 U (fun x => ‖p x‖ₑ) := by
  obtain ⟨C, hC, h⟩ := exists_weight
  obtain ⟨K, hK⟩ := Bg.LipH10Layer.proof U hL
  refine ⟨C * √(2 * max K 1), by positivity, fun v p hv => ?_⟩
  set B := √(∫ x in U, ‖p x‖ ^ 2) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB2 : B ^ 2 = ∫ x in U, ‖p x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have h1 := h U hL.isOpen hU ℝ v 1 (√(2 * max K 1) * B) (by norm_num) le_rfl (by positivity)
    hv.memLp fun t ht => by
      simp only [Real.norm_eq_abs, sq_abs, Real.rpow_one]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rcases le_or_gt t 2 with h2 | h2
      · refine (hK v p hv t ht).trans ?_
        rw [← hB2]
        have : t ^ 2 ≤ 2 * t := by nlinarith
        calc K * t ^ 2 * B ^ 2 ≤ max K 1 * (2 * t) * B ^ 2 := by
              gcongr; exact le_max_left _ _
          _ = _ := by ring
      · have e : Lip.layer U t = Lip.layer U 1 ∪ Lip.layer U 2 := by
          ext x
          simp only [mem_union, mem_ofPred_eq]
          constructor
          · exact fun hx => Or.inr ⟨hx.1, (infDist_le_one hU hx.1).trans_lt (by norm_num)⟩
          · rintro (hx | hx)
            · exact ⟨hx.1, by linarith [hx.2]⟩
            · exact ⟨hx.1, by linarith [hx.2]⟩
        have e' : Lip.layer U t = Lip.layer U 2 := by
          rw [e]; exact union_eq_right.2 fun x hx => ⟨hx.1, by linarith [hx.2]⟩
        rw [e']
        refine (hK v p hv 2 (by norm_num)).trans ?_
        rw [← hB2]
        calc K * 2 ^ 2 * B ^ 2 ≤ max K 1 * (2 * t) * B ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul (le_max_left _ _) (by linarith) (by norm_num) (by positivity)
          _ = _ := by ring
  rw [l2_enorm_eq hv.gradMemLp, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact h1

end PlanarDrift.WDir
