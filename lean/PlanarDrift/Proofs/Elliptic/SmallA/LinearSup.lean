module

public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Elliptic.SmallA.CellSum
public import PlanarDrift.Proofs.Elliptic.SmallA.Linear
import PlanarDrift.Proofs.Elliptic.SmallB.Concentration
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! `BC.LinearSup` (`u.BC.excess`, Step 3, §5.1): the supremum over a square of the divergence
and of the curl of the linear part of the residual. At one point they are linear functionals with
the kernels `∇G` and `J∇G`; the square is covered by `N²` squares of side `r/N ≤ 1/r`,
`N = ⌈r²⌉`, and in each the change is at most `Cη`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace SmallA

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η r : ℝ}

/-- The gradient of the kernel, or its rotation: the kernels of the divergence and of the curl. -/
noncomputable def kerS (s : Bool) (p : Plane) : Plane := if s then rot p else p

theorem norm_kerS (s : Bool) (p : Plane) : ‖kerS s p‖ = ‖p‖ := by
  cases s <;> simp [kerS, Spaces.norm_rot]

theorem kerS_sub (s : Bool) (p q : Plane) : kerS s p - kerS s q = kerS s (p - q) := by
  cases s
  · simp [kerS]
  · ext i; fin_cases i <;> simp [kerS, rot]; ring

theorem continuous_kerS (s : Bool) : Continuous (kerS s) := by
  cases s
  · have h : kerS false = id := by funext p; simp [kerS]
    rw [h]; exact continuous_id
  · have h : LipschitzWith 1 (kerS true) := LipschitzWith.of_dist_le_mul fun p q => by
      rw [dist_eq_norm, dist_eq_norm, kerS_sub, norm_kerS]; simp
    exact h.continuous

/-- The two derivatives: the divergence and the curl of the linear part, times `r²`. -/
noncomputable def linD (μ : Measure Drift) (η r : ℝ) (s : Bool) (b : Drift) (x : Plane) : ℝ :=
  ∫ y, ⟪η • kerS s (∇ (yukawa (r ^ 2)⁻¹) (x - y)), centered μ b y⟫

theorem integrable_kerS (hr : 0 < r) (η : ℝ) (s : Bool) (x : Plane) :
    Integrable fun y => η • kerS s (∇ (yukawa (r ^ 2)⁻¹) (x - y)) := by
  have h := (Kernels.integrable_gradient_yukawa (by positivity : 0 < (r ^ 2)⁻¹)).comp_sub_left x
  refine Integrable.smul η (h.norm.mono'
    ((continuous_kerS s).comp_aestronglyMeasurable h.aestronglyMeasurable)
      (.of_forall fun y => ?_))
  rw [norm_kerS]

theorem integrable_linD (hr : 0 < r) (s : Bool) (b : Drift) (x : Plane) :
    Integrable fun y => ⟪η • kerS s (∇ (yukawa (r ^ 2)⁻¹) (x - y)), centered μ b y⟫ := by
  have h := integrable_kerS hr η s x
  refine (h.norm.mul_const 2).mono' (h.aestronglyMeasurable.inner
    (measurable_centered b).aestronglyMeasurable) (.of_forall fun y => ?_)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_centered_le b y) (norm_nonneg _))

theorem inner_single (p : Plane) (i : Fin 2) : ⟪p, EuclideanSpace.single i (1 : ℝ)⟫ = p i := by
  rw [EuclideanSpace.inner_single_right]; simp

theorem linD_eq (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    r ^ 2 * divergence (linearResidual μ η r b) x = linD μ η r false b x ∧
    r ^ 2 * curl (linearResidual μ η r b) x = linD μ η r true b x := by
  have hm := aesm_drive (μ := μ) η b
  have hB := norm_drive_le (μ := μ) hη b
  have hf (i j : Fin 2) := fderiv_vec hr hm hB x (EuclideanSpace.single i (1 : ℝ)) j
  have hi (i j : Fin 2) : Integrable fun y => (η • centered μ b y) j *
      ⟪∇ (yukawa (r ^ 2)⁻¹) (x - y), EuclideanSpace.single i (1 : ℝ)⟫ := by
    have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)).integrable_comp
      (integrable_gradient hr hm hB x j)
    refine h.congr (.of_forall fun y => ?_)
    simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm]
  constructor
  · rw [divergence, mul_add, linearResidual_eq, hf, hf, ← integral_add (hi 0 0) (hi 1 1), linD]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [inner_single]
    simp only [real_inner_smul_left, Basic.inner_eq_sum, kerS, Bool.false_eq_true, ite_false,
      PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [curl, mul_sub, linearResidual_eq, hf, hf, ← integral_sub (hi 0 1) (hi 1 0), linD]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [inner_single]
    simp only [real_inner_smul_left, Basic.inner_eq_sum, kerS, ite_true, rot,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The change between two points, §5.1. -/
theorem exists_linD_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ]
    (η r : ℝ), 0 ≤ η → 0 < r → ∀ (s : Bool) (b : Drift) (x x' : Plane), ‖x - x'‖ ≤ r⁻¹ →
      |linD μ η r s b x - linD μ η r s b x'| ≤ C * η := by
  obtain ⟨M, hM⟩ := Bg.YukawaModulus.proof
  refine ⟨2 * (|M| + 1), by positivity, fun μ _ η r hη hr s b x x' hx => ?_⟩
  set h := r⁻¹ • (x - x') with hh
  have hn : ‖h‖ ≤ (r⁻¹) ^ 2 := by
    rw [hh, norm_smul, Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  obtain ⟨-, -, h3, h4⟩ := hM h
  have h5 : ‖h‖ ^ (1 / 2 : ℝ) ≤ r⁻¹ := by
    calc _ ≤ ((r⁻¹) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
      _ = r⁻¹ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hG := Kernels.integrable_gradient_yukawa hθ
  have hdi : Integrable fun y =>
      ‖∇ (yukawa (r ^ 2)⁻¹) (x - y) - ∇ (yukawa (r ^ 2)⁻¹) (x' - y)‖ :=
    ((hG.comp_sub_left x).sub (hG.comp_sub_left x')).norm
  have hd : ∫ y, ‖∇ (yukawa (r ^ 2)⁻¹) (x - y) - ∇ (yukawa (r ^ 2)⁻¹) (x' - y)‖ ≤ |M| := by
    rw [← integral_sub_left_eq_self _ volume x']
    have e (y : Plane) : ‖∇ (yukawa (r ^ 2)⁻¹) (x - (x' - y)) -
        ∇ (yukawa (r ^ 2)⁻¹) (x' - (x' - y))‖ =
        r⁻¹ * ‖∇ (yukawa 1) (r⁻¹ • y + h) - ∇ (yukawa 1) (r⁻¹ • y)‖ := by
      rw [gradient_yukawa_unit hr, gradient_yukawa_unit hr, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), hh, ← smul_add, sub_sub_cancel,
        show x - (x' - y) = y + (x - x') by abel]
    simp only [e]
    rw [integral_const_mul, integral_unit r fun w : Plane =>
      ‖∇ (yukawa 1) (w + h) - ∇ (yukawa 1) w‖, smul_eq_mul]
    calc _ ≤ r⁻¹ * (r ^ 2 * (|M| * r⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4.trans ?_)
            (by positivity)) (by positivity)
          exact mul_le_mul (le_abs_self M) h5 (by positivity) (abs_nonneg M)
      _ = |M| := by field_simp
  rw [linD, linD, ← integral_sub (integrable_linD hr s b x) (integrable_linD hr s b x'),
    ← Real.norm_eq_abs]
  calc _ ≤ ∫ y, 2 * η * ‖∇ (yukawa (r ^ 2)⁻¹) (x - y) - ∇ (yukawa (r ^ 2)⁻¹) (x' - y)‖ := by
        refine norm_integral_le_of_norm_le (hdi.const_mul _) (.of_forall fun y => ?_)
        rw [← inner_sub_left, ← smul_sub, kerS_sub]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hη, norm_kerS]
        calc _ ≤ η * ‖∇ (yukawa (r ^ 2)⁻¹) (x - y) - ∇ (yukawa (r ^ 2)⁻¹) (x' - y)‖ * 2 :=
              mul_le_mul_of_nonneg_left (norm_centered_le b y) (by positivity)
          _ = _ := by ring
    _ ≤ 2 * η * |M| := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by nlinarith

/-- The tail at one point, §5.1. -/
theorem exists_linD_tail (h : BC.Concentration.Stmt) : ∃ C c N : ℝ, 0 < C ∧ 0 < c ∧ 0 < N ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 < η → 1 ≤ r →
    ∀ (s : Bool) (x : Plane) (t : ℝ), 0 ≤ t →
      μ {b | t * (N * η * √(1 + Real.log r)) < |linD μ η r s b x|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * t ^ 2))) := by
  obtain ⟨C, c, hC, hc, hconc⟩ := h
  obtain ⟨N, hN, hsum⟩ := exists_cell_sum
  refine ⟨C, c, N, hC, hc, hN, fun μ _ Q η r hμ hη hr s x t ht => ?_⟩
  have hr0 : 0 < r := by linarith
  refine le_trans (measure_mono fun b hb => ?_)
    (hconc μ Q hμ _ (integrable_kerS hr0 η s x) t ht)
  simp only [mem_ofPred_eq, centered_apply] at hb ⊢
  rw [linD] at hb
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ht) hb
  have e (n : Fin 2 → ℤ) : (∫ y in {y | y - latticePoint n ∈ unitCell},
      ‖η • kerS s (∇ (yukawa (r ^ 2)⁻¹) (x - y))‖) ^ 2 =
      η ^ 2 * (∫ y in {y | y - latticePoint n ∈ unitCell}, ‖∇ (yukawa (r ^ 2)⁻¹) (x - y)‖) ^ 2 := by
    simp only [norm_smul, norm_kerS, Real.norm_of_nonneg hη.le]
    rw [integral_const_mul, mul_pow]
  simp only [e]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
  calc _ ≤ η * (N * √(1 + Real.log r)) := mul_le_mul_of_nonneg_left (hsum r hr x) hη.le
    _ = _ := by ring

/-- The points of the net: the centres of `N²` squares. -/
theorem exists_net {z : Plane} (hr : 1 ≤ r) : ∃ S : Finset Plane, (S.card : ℝ) ≤ 4 * r ^ 4 ∧
    ∀ x ∈ openSquare z r, ∃ y ∈ S, ‖x - y‖ ≤ r⁻¹ := by
  have hr0 : 0 < r := by linarith
  set N := ⌈r ^ 2⌉₊ with hN
  have h1 : r ^ 2 ≤ N := Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h1
  have h2 : (N : ℝ) ≤ 2 * r ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ r ^ 2)
    nlinarith
  refine ⟨Finset.univ.image fun k : Fin 2 → Fin N => subCentre z r N k, ?_, fun x hx => ?_⟩
  · have h3 : ((Finset.univ.image fun k : Fin 2 → Fin N => subCentre z r N k).card : ℝ) ≤
        (N : ℝ) ^ 2 := by
      refine le_trans (Nat.cast_le.2 Finset.card_image_le) (le_of_eq ?_)
      simp
    refine h3.trans ?_
    calc (N : ℝ) ^ 2 ≤ (2 * r ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  · set w : Fin 2 → ℝ := fun i => (x i - z i + r / 2) * (N / r) with hw
    have hw0 (i : Fin 2) : 0 ≤ w i := by
      have := (abs_lt.1 (hx i)).1
      exact mul_nonneg (by linarith) (by positivity)
    have hwN (i : Fin 2) : w i < N := by
      have := (abs_lt.1 (hx i)).2
      calc w i < r * (N / r) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = N := by field_simp
    refine ⟨subCentre z r N fun i => ⟨⌊w i⌋₊, (Nat.floor_lt (hw0 i)).2 (hwN i)⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    refine (Basic.norm_le_two_mul (K := r / N / 2) fun i => ?_).trans ?_
    · have e : (x - subCentre z r N fun i => ⟨⌊w i⌋₊, (Nat.floor_lt (hw0 i)).2 (hwN i)⟩) i =
          r / N * (w i - (⌊w i⌋₊ + 1 / 2)) := by
        simp only [subCentre, PiLp.sub_apply, hw]
        field_simp
        ring
      have f1 := Nat.floor_le (hw0 i)
      have f2 := Nat.lt_floor_add_one (w i)
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < r / N)]
      have f3 : |w i - (⌊w i⌋₊ + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ r / N * (1 / 2) := mul_le_mul_of_nonneg_left f3 (by positivity)
        _ = _ := by ring
    · rw [mul_div_cancel₀ _ two_ne_zero, div_le_iff₀ hN0]
      calc r = r⁻¹ * r ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end SmallA

open SmallA in
theorem BC.LinearSup.proof : BC.LinearSup.Stmt := by
  have h := BC.Concentration.proof
  obtain ⟨C₀, c, N, hC₀, hc, hN, htail⟩ := exists_linD_tail h
  obtain ⟨C₁, hC₁, hsub⟩ := exists_linD_sub_le
  set m := √(1 / c) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * (m * N + C₁) + 8 * C₀, by positivity, fun μ _ Q η r hμ hη hr z t ht => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨S, hS, hnet⟩ := exists_net (z := z) hr
  set L := √(1 + Real.log r) with hL
  have hL1 : 1 ≤ L := Real.one_le_sqrt.2 (by linarith [Real.log_nonneg hr])
  set E : Bool → Plane → Set Drift := fun s y => {b | m * t * (N * η * L) < |linD μ η r s b y|}
  have hE (s : Bool) (y : Plane) : μ (E s y) ≤ ENNReal.ofReal (C₀ * Real.exp (-t ^ 2)) := by
    refine (htail μ Q η r hμ hη hr s y (m * t) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, hm, Real.sq_sqrt (by positivity)]
    congr 4
    field_simp
  have hincl : {b : Drift | ∃ x ∈ openSquare z r, (2 * (m * N + C₁) + 8 * C₀) * t * η * L <
      r ^ 2 * (|divergence (linearResidual μ η r b) x| + |curl (linearResidual μ η r b) x|)} ⊆
      ⋃ y ∈ S, (E false y ∪ E true y) := by
    rintro b ⟨x, hx, hb⟩
    by_contra hno
    simp only [mem_iUnion, mem_union, not_exists, not_or] at hno
    obtain ⟨y, hy, hxy⟩ := hnet x hx
    have h1 (s : Bool) : |linD μ η r s b x| ≤ m * t * (N * η * L) + C₁ * η := by
      have h2 := hsub μ η r hη.le hr0 s b x y hxy
      have h3 : |linD μ η r s b y| ≤ m * t * (N * η * L) := by
        cases s
        · exact not_lt.1 (hno y hy).1
        · exact not_lt.1 (hno y hy).2
      linarith [abs_sub_abs_le_abs_sub (linD μ η r s b x) (linD μ η r s b y)]
    obtain ⟨e1, e2⟩ := linD_eq (μ := μ) hη.le hr0 b x
    have hr2 : r ^ 2 = |r ^ 2| := (abs_of_pos (by positivity)).symm
    rw [mul_add (r ^ 2), hr2, ← abs_mul, ← abs_mul, e1, e2] at hb
    have h4 : C₁ * η ≤ C₁ * η * (t * L) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ht hL1)
    have h5 : 0 ≤ 8 * C₀ * t * η * L := by positivity
    have h6 : (2 * (m * N + C₁) + 8 * C₀) * t * η * L =
      2 * (m * t * (N * η * L) + C₁ * η * (t * L)) + 8 * C₀ * t * η * L := by ring
    linarith [h1 false, h1 true]
  calc _ ≤ μ (⋃ y ∈ S, (E false y ∪ E true y)) := measure_mono hincl
    _ ≤ ∑ y ∈ S, μ (E false y ∪ E true y) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ S, ENNReal.ofReal (2 * (C₀ * Real.exp (-t ^ 2))) := by
        refine Finset.sum_le_sum fun y _ => (measure_union_le _ _).trans
          ((add_le_add (hE false y) (hE true y)).trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (S.card * (2 * (C₀ * Real.exp (-t ^ 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (S.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ 4 * r ^ 4 * (2 * (C₀ * Real.exp (-t ^ 2))) := by gcongr
          _ = 8 * C₀ * (r ^ 4 * Real.exp (-t ^ 2)) := by ring
          _ ≤ (2 * (m * N + C₁) + 8 * C₀) * (r ^ 4 * Real.exp (-t ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : 0 < 2 * (m * N + C₁) := by positivity
              linarith
          _ = _ := by ring

end PlanarDrift
