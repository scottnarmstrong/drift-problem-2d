module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Density.TileSums.Compare
public import PlanarDrift.Statements.Density.Neighbors

/-! Target `Density.TypicalProb.Stmt` (`u.s910.typical.prob`, §9.2): the event `𝒢` has the
probability at least `1 - g_r`. A union bound for (i)–(iii), with `Density.GoodScale.Stmt`, and
Chebyshev's inequality for (iv), with `Density.TileAverage.Stmt` for `p = 1` and the uniform measure
on the centres of the tiles. The number `δ` is `(2 g_r)^{1/4}` and `P₀` is at least eight. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensTiles

/-! ### The uniform measure on the centres -/

/-- The uniform probability measure on finitely many points. -/
noncomputable def pointMeasure {ι : Type*} [Fintype ι] (A : ι → Plane) : Measure Plane :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (A k)

section

variable {ι : Type*} [Fintype ι] (A : ι → Plane)

lemma pointMeasure_apply {s : Set Plane} (hs : MeasurableSet s) :
    pointMeasure A s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k, s.indicator 1 (A k) := by
  simp only [pointMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

lemma isProbabilityMeasure_pointMeasure [Nonempty ι] : IsProbabilityMeasure (pointMeasure A) := by
  constructor
  rw [pointMeasure_apply A .univ]
  simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma integral_pointMeasure (f : Plane → ℝ) :
    ∫ x, f x ∂pointMeasure A = (Fintype.card ι : ℝ)⁻¹ * ∑ k, f (A k) := by
  rw [pointMeasure, integral_smul_measure, integral_finsetSum_measure fun k _ =>
    integrable_dirac enorm_lt_top]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_dirac, smul_eq_mul]

lemma pointMeasure_ball : ∃ D : ℝ, pointMeasure A (ball 0 D)ᶜ = 0 := by
  refine ⟨∑ k, ‖A k‖ + 1, ?_⟩
  rw [pointMeasure_apply A isOpen_ball.measurableSet.compl]
  have : ∀ k, (ball (0 : Plane) (∑ k, ‖A k‖ + 1))ᶜ.indicator (1 : Plane → ℝ≥0∞) (A k) = 0 :=
    fun k => by
      refine indicator_of_notMem (notMem_compl_iff.2 ?_) _
      rw [mem_ball, dist_zero_right]
      have := Finset.single_le_sum (f := fun k => ‖A k‖) (fun k _ => norm_nonneg _)
        (Finset.mem_univ k)
      linarith only [this]
  simp only [this, Finset.sum_const_zero, mul_zero]

end

/-- At most 34 numbers lie in a closed interval of length 33. -/
private lemma card_near_le {N : ℕ} (c : ℝ) (s : Finset (Fin N))
    (hs : ∀ k ∈ s, |((k : ℕ) : ℝ) - c| ≤ 33 / 2) : s.card ≤ 34 := by
  have h1 : s.card ≤ (Finset.Icc ⌈c - 33 / 2⌉ ⌊c + 33 / 2⌋).card := by
    refine Finset.card_le_card_of_injOn (fun k => ((k : ℕ) : ℤ)) (fun k hk => ?_) fun k _ k' _ h =>
      Fin.ext (by have h' : ((k : ℕ) : ℤ) = ((k' : ℕ) : ℤ) := h; exact_mod_cast h')
    have h2 := abs_le.1 (hs k hk)
    rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    push_cast
    exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
  refine h1.trans ?_
  rw [Int.card_Icc]
  have h2 := Int.floor_le (c + 33 / 2)
  have h3 := Int.le_ceil (c - 33 / 2)
  have h4 : ⌊c + 33 / 2⌋ - ⌈c - 33 / 2⌉ ≤ 33 := by
    have : ((⌊c + 33 / 2⌋ - ⌈c - 33 / 2⌉ : ℤ) : ℝ) ≤ 33 := by
      push_cast; linarith only [h2, h3]
    exact_mod_cast this
  omega

/-- The mass which a closed square of side `32h + 1` can have. -/
private lemma pointMeasure_square_le {r : ℝ} {N : ℕ} (hN : 0 < N) (hh : 1 ≤ r / N) (y u z : Plane) :
    pointMeasure (fun k : Fin 2 → Fin N => subCentre y r N k + u)
      {x | ∀ i, |x i - z i| ≤ (4 * 8 * (r / N) + 1) / 2} ≤ ENNReal.ofReal (1156 / (N : ℝ) ^ 2) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < r / N := one_pos.trans_le hh
  have hr0 : 0 < r := (div_pos_iff_of_pos_right hN0).1 hh0
  set T : Set Plane := {x | ∀ i, |x i - z i| ≤ (4 * 8 * (r / N) + 1) / 2} with hT
  have hTm : MeasurableSet T := by
    have : T = ⋂ i : Fin 2, {x : Plane | |x i - z i| ≤ (4 * 8 * (r / N) + 1) / 2} := by
      ext x; simp [hT]
    rw [this]
    refine MeasurableSet.iInter fun i => (isClosed_le ?_ continuous_const).measurableSet
    have hc : Continuous fun x : Plane => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    fun_prop
  set c : Fin 2 → ℝ := fun i => (z i - u i - y i + r / 2) / (r / N) - 1 / 2 with hc
  set S : Fin 2 → Finset (Fin N) := fun i =>
    Finset.univ.filter fun k => |((k : ℕ) : ℝ) - c i| ≤ 33 / 2 with hS
  have hsub : ∀ k : Fin 2 → Fin N, subCentre y r N k + u ∈ T → k ∈ Fintype.piFinset S := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hk i
    have h2 : (subCentre y r N k + u) i - z i = r / N * (((k i : ℕ) : ℝ) - c i) := by
      simp only [PiLp.add_apply, subCentre, hc]
      field_simp
      ring
    rw [h2, abs_mul, abs_of_pos hh0] at h1
    by_contra h3
    have h4 := mul_lt_mul_of_pos_left (not_le.1 h3) hh0
    linarith only [h1, h4, hh]
  have hcard : (Fintype.piFinset S).card ≤ 1156 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_two]
    have := fun i => card_near_le (c i) (S i) fun k hk => (Finset.mem_filter.1 hk).2
    exact (Nat.mul_le_mul (this 0) (this 1)).trans (by norm_num)
  have hsum : ∑ k : Fin 2 → Fin N, T.indicator (1 : Plane → ℝ≥0∞) (subCentre y r N k + u) ≤
      1156 := by
    calc _ ≤ ∑ k : Fin 2 → Fin N, if k ∈ Fintype.piFinset S then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : subCentre y r N k + u ∈ T
          · rw [indicator_of_mem hk, ite_eq_left (hsub k hk), Pi.one_apply]
          · rw [indicator_of_notMem hk]; exact zero_le
      _ = ((Fintype.piFinset S).card : ℝ≥0∞) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ 1156 := by exact_mod_cast hcard
  rw [pointMeasure_apply _ hTm, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul]
  refine mul_le_mul' (le_of_eq ?_) (hsum.trans (le_of_eq (by norm_num)))
  congr 1
  rw [ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
  simp

/-- Chebyshev's inequality for assertion (iv), §9.2, from Lemma 9.5 for one length. -/
private lemma measure_mean_le (hL : Density.LocalTerm.Stmt) {μ : Measure Drift}
    {CT η r : ℝ} (hη : 0 < η) {N : ℕ} (hN : 0 < N) (hh : 1 ≤ r / N)
    (hT : ∀ (ν : Measure Plane) [IsProbabilityMeasure ν] (m : ℝ),
      (∃ D : ℝ, ν (ball 0 D)ᶜ = 0) → 0 ≤ m →
      (∀ z : Plane, ν {x | ∀ i, |x i - z i| ≤ (4 * 8 * (r / N) + 1) / 2} ≤ ENNReal.ofReal m) →
        ∫⁻ b : Drift, ENNReal.ofReal ((∫ a, (localTerm η b 8 (r / N) a -
            ∫ b' : Drift, localTerm η b' 8 (r / N) a ∂μ) ∂ν) ^ (2 * 1)) ∂μ ≤
          ENNReal.ofReal (CT * ((1 + Real.log (r / N)) ^ 2 * m) ^ 1)) (y x : Plane) :
    μ {b | 1 < |((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
      (localTerm η b 8 (r / N) (subCentre y r N k + x) -
        ∫ b' : Drift, localTerm η b' 8 (r / N) (subCentre y r N k + x) ∂μ)|} ≤
      ENNReal.ofReal (CT * ((1 + Real.log (r / N)) ^ 2 * (1156 / (N : ℝ) ^ 2))) := by
  have : Nonempty (Fin 2 → Fin N) := ⟨fun _ => ⟨0, hN⟩⟩
  have hprob := isProbabilityMeasure_pointMeasure fun k : Fin 2 → Fin N => subCentre y r N k + x
  have hcard : (Fintype.card (Fin 2 → Fin N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have h1 := hT (pointMeasure fun k : Fin 2 → Fin N => subCentre y r N k + x)
    (1156 / (N : ℝ) ^ 2) (pointMeasure_ball _) (by positivity)
    (fun z => pointMeasure_square_le hN hh y x z)
  simp only [integral_pointMeasure, hcard, mul_one, pow_one] at h1
  obtain ⟨Y, hY⟩ : ∃ Y : Drift → ℝ, ∀ b, Y b = ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
      (localTerm η b 8 (r / N) (subCentre y r N k + x) -
        ∫ b' : Drift, localTerm η b' 8 (r / N) (subCentre y r N k + x) ∂μ) := ⟨_, fun _ => rfl⟩
  have hYm : Measurable Y := by
    have h2 : Measurable fun b : Drift => ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
        (localTerm η b 8 (r / N) (subCentre y r N k + x) -
          ∫ b' : Drift, localTerm η b' 8 (r / N) (subCentre y r N k + x) ∂μ) := by
      refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => Measurable.sub_const ?_ _) _
      exact ((hL.2.2.2 η 8 (r / N) hη le_rfl (by linarith)).1 _).mono
        (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
    simpa only [← hY] using h2
  simp only [← hY] at h1 ⊢
  refine (meas_le_lintegral₀ (f := fun b => ENNReal.ofReal (Y b ^ 2))
    (hYm.pow_const 2).ennreal_ofReal.aemeasurable fun b hb => ?_).trans h1
  have hb' : 1 < |Y b| := hb
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs]
  exact one_le_pow₀ hb'.le

/-- The event `𝒢` fails only if one of the assertions (i)–(iv) fails for one tile. -/
private lemma notTypical_subset {μ : Measure Drift} {η δ₀ δ r h : ℝ} (y u : Plane) {N : ℕ}
    (hh : h = r / N) (hh0 : 0 < h) (hNh : N * h = r) {a : (Fin 2 → Fin N) → Bool → Plane}
    (ha : ∀ k e, a k e = subCentre y r N k + if e then u else 0) :
    {b | ¬IsTypical μ η δ₀ δ r y u N b} ⊆
      (⋃ q : ((Fin 2 → Fin N) × Bool) × Fin N, {b : Drift | 2 ^ ((q.2 : ℕ) + 1) * h ≤ r / 4 ∧
        ¬IsGoodSquare η (runningDiffusivity μ η (2 ^ (q.2 : ℕ) * h)) (2 ^ (q.2 : ℕ) * h) δ b
          (a q.1.1 q.1.2) (16 * (2 ^ (q.2 : ℕ) * h))}) ∪
      {b | ¬IsGoodSquare η (runningDiffusivity μ η r) r δ₀ b y (7 * r)} ∪
      (⋃ q : (Fin 2 → Fin N) × Bool,
        {b | ¬IsGoodSquare η (runningDiffusivity μ η h) h δ₀ b (a q.1 q.2) (8 * h)}) ∪
      ⋃ e : Bool, {b | 1 < η * h ∧ 1 < |((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
        (localTerm η b 8 (r / N) (subCentre y r N k + if e then u else 0) - ∫ b' : Drift,
          localTerm η b' 8 (r / N) (subCentre y r N k + if e then u else 0) ∂μ)|} := by
  intro b hb
  by_contra hno
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hno
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hno
  have hae : ∀ k x, x = subCentre y r N k ∨ x = subCentre y r N k + u → ∃ e, x = a k e := by
    rintro k x (rfl | rfl)
    · exact ⟨false, by simp [ha]⟩
    · exact ⟨true, by simp [ha]⟩
  refine hb ⟨fun k x hx i hi => ?_, by_contra h2, fun _ k x hx => ?_, fun hηh x hx => ?_⟩
  · obtain ⟨e, rfl⟩ := hae k x hx
    rw [← hh] at hi ⊢
    have hiN : i < N := by
      have h5 : (2 : ℝ) ^ (i + 1) * 4 ≤ N := by
        have h7 : 2 ^ (i + 1) * 4 * h ≤ N * h := by rw [hNh]; linarith only [hi]
        exact le_of_mul_le_mul_right h7 hh0
      have h6 : 2 ^ (i + 1) * 4 ≤ N := by exact_mod_cast h5
      have := Nat.lt_two_pow_self (n := i)
      rw [pow_succ] at h6
      omega
    by_contra hng
    exact h1 ((k, e), ⟨i, hiN⟩) ⟨hi, hng⟩
  · obtain ⟨e, rfl⟩ := hae k x hx
    rw [← hh]
    by_contra hng
    exact h3 (k, e) hng
  · obtain ⟨e, rfl⟩ : ∃ e : Bool, x = if e then u else 0 := by
      rcases hx with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    by_contra hng
    exact h4 e ⟨by rwa [hh], not_le.1 hng⟩

/-- The sum of the bounds, §9.2. -/
private lemma sum_bounds {g G N P A B K κ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 300)
    (hG : G = (g ^ 2)⁻¹) (hN : 1 ≤ N) (hNG : N ≤ 2 * G) (hP : 8 ≤ P) (hA : 0 ≤ A)
    (hκ : κ = A * (2 * g) ^ P) (hK : K = 40 * (A * 2 ^ P) + 2 * B) (hKg : K * g ≤ 1) :
    N ^ 2 * 2 * N * κ + κ + N ^ 2 * 2 * κ + 2 * (B * g ^ 2) ≤ g := by
  have hG0 : 0 < G := by rw [hG]; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hN3 : N ^ 3 ≤ 8 * G ^ 3 := by
    calc N ^ 3 ≤ (2 * G) ^ 3 := by gcongr
      _ = _ := by ring
  have hκg : G ^ 3 * κ ≤ A * 2 ^ P * g ^ 2 := by
    have h1 : (2 * g) ^ P ≤ 2 ^ P * g ^ 8 := by
      rw [Real.mul_rpow two_pos.le hg.le, ← Real.rpow_natCast g 8]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge hg (hg1.trans (by norm_num)) (by exact_mod_cast hP)
    calc G ^ 3 * κ ≤ G ^ 3 * (A * (2 ^ P * g ^ 8)) := by rw [hκ]; gcongr
      _ = _ := by rw [hG]; field_simp
  have hcount : N ^ 2 * 2 * N + 1 + N ^ 2 * 2 ≤ 40 * G ^ 3 := by
    have h2 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN (Nat.le_succ 2)
    have h3 : 1 ≤ N ^ 3 := one_le_pow₀ hN
    linarith only [hN3, h2, h3]
  calc _ = (N ^ 2 * 2 * N + 1 + N ^ 2 * 2) * κ + 2 * (B * g ^ 2) := by ring
    _ ≤ 40 * G ^ 3 * κ + 2 * (B * g ^ 2) := by gcongr
    _ ≤ 40 * (A * 2 ^ P * g ^ 2) + 2 * (B * g ^ 2) := by linarith only [hκg]
    _ = K * g * g := by rw [hK]; ring
    _ ≤ 1 * g := mul_le_mul_of_nonneg_right hKg hg.le
    _ = g := one_mul g

/-! ### The conditions on `g_r` -/

/-- What is needed of `g = g_r`: `δ = (2g)^{1/4}` is small, and so are the exceptional sets. -/
private lemma eventually_small (K : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ 1 / 300 ∧ K * g ≤ 1 ∧ 1 + 2 * Real.log g⁻¹ ≤ g⁻¹ / 2 ∧
      (2 * g) ^ (1 / 4 : ℝ) * (2 + 2 * Real.log g⁻¹) ≤ δ₀ := by
  filter_upwards [eventually_pos, eventually_le (by norm_num : (0 : ℝ) < 1 / 300),
    eventually_const_mul_rpow_le K one_pos one_pos, eventually_le_log_inv 1,
    eventually_log_pow_mul_rpow_le 3 1 (by norm_num : (1 / 2 : ℝ) < 1),
    eventually_const_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_log_pow_mul_rpow_le 8 1 (by norm_num : (1 / 8 : ℝ) < 1 / 4),
    eventually_const_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 8) hδ₀]
    with g hg h1 h2 h3 h4 h5 h6 h7
  rw [Real.rpow_one] at h2 h4
  rw [pow_one] at h4 h6
  rw [one_mul] at h5 h7
  refine ⟨h1, h2, ?_, ?_⟩
  · have h9 : (1 + 2 * Real.log g⁻¹) * 2 * g ≤ 1 := by linarith only [h1, h4, h5]
    have h10 := (le_div_iff₀ hg).2 h9
    rw [one_div] at h10
    linarith only [h10]
  · have h8 : (2 * g) ^ (1 / 4 : ℝ) ≤ 2 * g ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow two_pos.le hg.le]
      gcongr
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    calc _ ≤ 2 * g ^ (1 / 4 : ℝ) * (4 * Real.log g⁻¹) :=
          mul_le_mul h8 (by linarith only [h3]) (by linarith only [h3])
            (mul_nonneg zero_le_two (Real.rpow_nonneg hg.le _))
      _ = 8 * Real.log g⁻¹ * g ^ (1 / 4 : ℝ) := by ring
      _ ≤ δ₀ := h6.trans h7

/-- Couplings at comparable lengths. -/
private lemma coupling_le_two_mul {η Q r s N : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hs : 1 ≤ s)
    (hsr : s ≤ r) (hN : r ≤ N * s) (hlog : Real.log N ≤ (coupling η Q r)⁻¹ / 2) :
    coupling η Q s ≤ 2 * coupling η Q r := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hr0 : 0 < r := hs0.trans_le hsr
  have hN0 : 0 < N := pos_of_mul_pos_left (hr0.trans_le hN) hs0.le
  have hg := coupling_pos hη hQ r
  have hgs := coupling_pos hη hQ s
  have h1 := coupling_inv (η := η) (Q := Q) hs
  have h2 := coupling_inv (η := η) (Q := Q) (hs.trans hsr)
  have h3 := Real.log_le_log hr0 hN
  rw [Real.log_mul hN0.ne' hs0.ne'] at h3
  have h4 : (coupling η Q r)⁻¹ / 2 ≤ (coupling η Q s)⁻¹ := by
    linarith only [h1, h2, h3, hlog]
  rw [← one_div, ← one_div, div_div, div_le_div_iff₀ (mul_pos hg two_pos) hgs] at h4
  linarith only [h4]

/-- The union bound, §9.2, for given bounds of the single events. -/
private lemma measure_notTypical_le {μ : Measure Drift} {η δ₀ δ r h κ T : ℝ} (y u : Plane) {N : ℕ}
    (hh : h = r / N) (hh1 : 1 ≤ h) (hNh : N * h = r) (hhr : h ≤ r) (hδδ₀ : δ ≤ δ₀) (hδ₀ : δ₀ ≤ 1)
    (hκ0 : 0 ≤ κ) (hT0 : 0 ≤ T)
    (hgood : ∀ s, h ≤ s → s ≤ r → ∀ S, s ≤ S → S ≤ 16 * s → ∀ δ', δ ≤ δ' → δ' ≤ 1 → ∀ x,
      μ {b | ¬IsGoodSquare η (runningDiffusivity μ η s) s δ' b x S} ≤ ENNReal.ofReal κ)
    (hmean : 1 < η * h → ∀ x, μ {b : Drift | 1 < |((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
      (localTerm η b 8 (r / N) (subCentre y r N k + x) -
        ∫ b' : Drift, localTerm η b' 8 (r / N) (subCentre y r N k + x) ∂μ)|} ≤
      ENNReal.ofReal T) :
    μ {b | ¬IsTypical μ η δ₀ δ r y u N b} ≤
      ENNReal.ofReal ((N : ℝ) ^ 2 * 2 * N * κ + κ + N ^ 2 * 2 * κ + 2 * T) := by
  -- the exceptional sets
  obtain ⟨a, ha⟩ : ∃ a : (Fin 2 → Fin N) → Bool → Plane,
    ∀ k e, a k e = subCentre y r N k + if e then u else 0 := ⟨_, fun _ _ => rfl⟩
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  have hr0 : 0 ≤ r := hh0.trans hhr
  have hm₁ : ∀ q : ((Fin 2 → Fin N) × Bool) × Fin N, μ {b : Drift |
      2 ^ ((q.2 : ℕ) + 1) * h ≤ r / 4 ∧ ¬IsGoodSquare η
        (runningDiffusivity μ η (2 ^ (q.2 : ℕ) * h)) (2 ^ (q.2 : ℕ) * h) δ b (a q.1.1 q.1.2)
          (16 * (2 ^ (q.2 : ℕ) * h))} ≤ ENNReal.ofReal κ := fun q => by
    by_cases hq : 2 ^ ((q.2 : ℕ) + 1) * h ≤ r / 4
    · have h1 : h ≤ 2 ^ (q.2 : ℕ) * h :=
        le_mul_of_one_le_left hh0 (one_le_pow₀ one_le_two)
      have h2 : 2 ^ (q.2 : ℕ) * h ≤ r := by
        rw [pow_succ] at hq
        linarith only [hq, hr0]
      simp only [hq, true_and]
      exact hgood _ h1 h2 _ (by linarith only [hh0, h1]) le_rfl δ le_rfl (hδδ₀.trans hδ₀) _
    · simp [hq]
  have hm₂ := hgood r hhr le_rfl (7 * r) (by linarith only [hr0]) (by linarith only [hr0]) δ₀
    hδδ₀ hδ₀ y
  have hm₃ := fun q : (Fin 2 → Fin N) × Bool =>
    hgood h le_rfl hhr (8 * h) (by linarith only [hh0]) (by linarith only [hh0]) δ₀ hδδ₀ hδ₀
      (a q.1 q.2)
  have hm₄ : ∀ e : Bool, μ {b : Drift | 1 < η * h ∧
      1 < |((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N,
        (localTerm η b 8 (r / N) (subCentre y r N k + if e then u else 0) - ∫ b' : Drift,
          localTerm η b' 8 (r / N) (subCentre y r N k + if e then u else 0) ∂μ)|} ≤
      ENNReal.ofReal T := fun e => by
    by_cases hηh1 : 1 < η * h
    · simp only [hηh1, true_and]
      exact hmean hηh1 _
    · simp only [hηh1, false_and, ofPred_false, measure_empty, zero_le]
  -- the union bound
  have hsum : ∀ {ι : Type} [Fintype ι] (B : ι → Set Drift) (t : ℝ), 0 ≤ t →
      (∀ i, μ (B i) ≤ ENNReal.ofReal t) → μ (⋃ i, B i) ≤ ENNReal.ofReal (Fintype.card ι * t) := by
    intro ι _ B t ht hB
    refine (measure_iUnion_fintype_le μ B).trans ((Finset.sum_le_sum fun i _ => hB i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (measure_mono (notTypical_subset y u hh (one_pos.trans_le hh1) hNh ha)).trans
    (((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
        (hsum _ κ hκ0 hm₁) hm₂)) (hsum _ κ hκ0 hm₃))) (hsum _ _ hT0 hm₄))).trans ?_)
  have hc : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ (n : ℝ) * t := fun n _ ht =>
    mul_nonneg n.cast_nonneg ht
  rw [← ENNReal.ofReal_add (hc _ hκ0) hκ0,
    ← ENNReal.ofReal_add (add_nonneg (hc _ hκ0) hκ0) (hc _ hκ0),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hc _ hκ0) hκ0) (hc _ hκ0)) (hc _ hT0)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- The numbers in the proof: the number of tiles, their side and `δ = (2g)^{1/4}`. -/
private lemma tile_numbers {η r g G δ₀ : ℝ} {N : ℕ} (hη0 : 0 < η) (hηh : η ≤ 1 / 2)
    (hηr' : 300 < η * r) (hg : 0 < g) (hg1 : g ≤ 1 / 300) (hG : G = (g ^ 2)⁻¹)
    (hNdef : N = ⌈min (η * r) (g ^ (-2 : ℝ))⌉₊)
    (hgδ : (2 * g) ^ (1 / 4 : ℝ) * (2 + 2 * Real.log g⁻¹) ≤ δ₀) :
    (300 : ℝ) ≤ N ∧ (N : ℝ) ≤ r ∧ (N : ℝ) ≤ 2 * G ∧ ((N : ℝ) < η * r → G ≤ N) ∧
      Real.log N ≤ 1 + 2 * Real.log g⁻¹ ∧
      (2 * g) ^ (1 / 4 : ℝ) * (1 + Real.log N) ≤ δ₀ := by
  have hrpow : g ^ (-2 : ℝ) = G := by
    rw [hG, Real.rpow_neg hg.le]
    norm_num
  have hG300 : 300 ≤ G := by
    have h1 : g ^ 2 ≤ 1 / 300 :=
      (pow_le_of_le_one hg.le (hg1.trans (by norm_num)) two_ne_zero).trans hg1
    rw [hG, ← one_div, le_div_iff₀ (pow_pos hg 2)]
    linarith only [h1]
  rw [hrpow] at hNdef
  -- the number of tiles
  have hmin : 300 ≤ min (η * r) G := le_min hηr'.le hG300
  have hNge : min (η * r) G ≤ N := by rw [hNdef]; exact Nat.le_ceil _
  have hNlt : (N : ℝ) < min (η * r) G + 1 := by
    rw [hNdef]; exact Nat.ceil_lt_add_one (by linarith only [hmin])
  have hN300 : (300 : ℝ) ≤ N := hmin.trans hNge
  have hN0 : (0 : ℝ) < N := by linarith only [hN300]
  have hNr : (N : ℝ) ≤ r := by
    have h1 := min_le_left (η * r) G
    have h2 : 0 < r := pos_of_mul_pos_right (by linarith only [hηr']) hη0.le
    have h3 := mul_le_mul_of_nonneg_right hηh h2.le
    linarith only [h1, h3, hNlt, hηr']
  have hNG : (N : ℝ) ≤ 2 * G := by
    have := min_le_right (η * r) G
    linarith only [this, hNlt, hG300]
  have hlogN : Real.log N ≤ 1 + 2 * Real.log g⁻¹ := by
    have h1 := Real.log_le_log hN0 hNG
    rw [hG, Real.log_mul two_ne_zero (by positivity), ← inv_pow, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, Real.log_two_lt_d9]
  refine ⟨hN300, hNr, hNG, fun h1 => ?_, hlogN, le_trans ?_ hgδ⟩
  · rcases le_total (η * r) G with h2 | h2
    · rw [min_eq_left h2] at hNge
      linarith only [h1, hNge]
    · rwa [min_eq_right h2] at hNge
  · exact mul_le_mul_of_nonneg_left (by linarith only [hlogN])
      (Real.rpow_nonneg (mul_nonneg zero_le_two hg.le) _)

end DensTiles

open DensTiles in
/-- `u.s910.typical.prob`, §9.2. -/
theorem Density.TypicalProb.proof_of (hGS : Density.GoodScale.Stmt)
    (hTA : Density.TileAverage.Stmt) (hL : Density.LocalTerm.Stmt) :
    Density.TypicalProb.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨⟨CG, hGS⟩, -⟩ := hGS
  obtain ⟨PG, hGS⟩ := hGS μ Q hμ
  have hU := hGS 0 (1 / 4) 16 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max PG 8, fun C₀ => ?_⟩
  obtain ⟨α₀, hα₀, hTA⟩ := hTA C₀
  obtain ⟨CT, hTA⟩ := hTA 1 le_rfl
  refine ⟨α₀, hα₀, fun δ₀ hδ₀ Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hU⟩ := hU Cst P hCst ((le_max_left _ _).trans hP)
  have hP8 : 8 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨K, hK⟩ : ∃ K, K = 40 * (|CG| * 256 * 2 ^ P) + 2 * (|CT| * 1156) := ⟨_, rfl⟩
  obtain ⟨η₂, hη₂, hsm⟩ := exists_eta_of_eventually (eventually_small K hδ₀.1) hQ
  refine ⟨min (min η₁ η₂) (1 / 2), lt_min (lt_min hη₁ hη₂) (by norm_num),
    fun η hη R hR hI r N hηr hrR hNdef hNB => ?_⟩
  have hη0 : 0 < η := hη.1
  have hηh : η ≤ 1 / 2 := hη.2.trans (min_le_right _ _)
  replace hU := hU η ⟨hη0, hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ R hR hI
  replace hsm := hsm η ⟨hη0, hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hηr' : 300 < η * r := by rwa [div_lt_iff₀' hη0] at hηr
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith only [hηr']) hη0.le
  have hr600 : 600 ≤ r := by
    have := mul_le_mul_of_nonneg_right hηh hr0.le
    linarith only [this, hηr']
  have hr1 : 1 ≤ r := by linarith only [hr600]
  obtain ⟨hg1, hKg, hglog, hgδ⟩ := hsm r
  have hg := coupling_pos hη0 hQ r
  -- `1 + log r ≤ g_r⁻¹`
  have hlogr : 1 + Real.log r ≤ (coupling η Q r)⁻¹ := by
    have h1 := (hsm 1).1
    have h2 := coupling_inv (η := η) (Q := Q) (le_refl 1)
    rw [Real.log_one, add_zero] at h2
    rw [coupling_inv hr1, ← h2]
    have h3 := (one_le_inv₀ (coupling_pos hη0 hQ 1)).2 (h1.trans (by norm_num))
    linarith only [h3]
  set g := coupling η Q r with hgdef
  obtain ⟨G, hG⟩ : ∃ G, G = (g ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨hN300, hNr, hNG, hGN, hlogN, hδN⟩ :=
    tile_numbers hη0 hηh hηr' hg hg1 hG hNdef hgδ
  have hN300' : 300 ≤ N := by exact_mod_cast hN300
  have hN0 : (0 : ℝ) < N := by linarith only [hN300]
  have hNpos : 0 < N := by omega
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith only [hN300])
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 * g) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at hδN
  have hδδ₀ : δ ≤ δ₀ :=
    (le_mul_of_one_le_right hδ0.le (le_add_of_nonneg_right hlogN0)).trans hδN
  have hδ1 : δ ≤ 1 := hδδ₀.trans hδ₀.2
  refine ⟨hN300', hNr, δ, hδ0.le, hδN, fun y u => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = r / N := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by rw [hh]; exact (one_le_div hN0).2 hNr
  have hNh : N * h = r := by rw [hh]; field_simp
  have hhr : h ≤ r :=
    (le_mul_of_one_le_left (zero_le_one.trans hh1)
      (by linarith only [hN300] : (1 : ℝ) ≤ N)).trans hNh.le
  -- one good square
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |CG| * 256 * (2 * g) ^ P := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hgood : ∀ s, h ≤ s → s ≤ r → ∀ S, s ≤ S → S ≤ 16 * s → ∀ δ', δ ≤ δ' → δ' ≤ 1 → ∀ x,
      μ {b | ¬IsGoodSquare η (runningDiffusivity μ η s) s δ' b x S} ≤ ENNReal.ofReal κ := by
    intro s hhs hsr S hsS hS16 δ' hδ' hδ'1 x
    have hs1 : 1 ≤ s := hh1.trans hhs
    have hgs := coupling_pos hη0 hQ s
    have h2g : coupling η Q s ≤ 2 * g := coupling_le_two_mul (N := N) hη0 hQ hs1 hsr
      (by rw [← hNh]; gcongr) (hlogN.trans hglog)
    have h1 := hU s ⟨hs1, hsr.trans hrR⟩ S hsS (by simpa using hS16) x
    have hδs : coupling η Q s ^ (1 / 4 : ℝ) ≤ δ' := by
      refine le_trans ?_ hδ'
      rw [hδ]
      exact Real.rpow_le_rpow hgs.le h2g (by norm_num)
    refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro b hb hgb
      exact hb (goodSquare_mono hδs hδ'1 hgb)
    · rw [mul_zero, sub_zero, hκ]
      have h16 : (0 : ℝ) ≤ 16 ^ 2 := by norm_num
      calc CG * 16 ^ 2 * coupling η Q s ^ P ≤ |CG| * 16 ^ 2 * (2 * g) ^ P :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) h16)
              (Real.rpow_le_rpow hgs.le h2g (by linarith only [hP8]))
              (Real.rpow_nonneg hgs.le _) (mul_nonneg (abs_nonneg _) h16)
        _ = _ := by norm_num
  refine (measure_notTypical_le y u hh hh1 hNh hhr hδδ₀ hδ₀.2 hκ0
    (mul_nonneg (mul_nonneg (abs_nonneg CT) (Nat.ofNat_nonneg 1156)) (sq_nonneg g)) hgood
      fun hηh1 x => ?_).trans
    (ENNReal.ofReal_le_ofReal (sum_bounds (A := |CG| * 256) (B := |CT| * 1156) hg
      hg1 hG (by linarith only [hN300] : (1 : ℝ) ≤ N) hNG hP8
      (mul_nonneg (abs_nonneg CG) (Nat.ofNat_nonneg 256)) hκ hK hKg))
  -- here `N ≥ g⁻²`
  replace hGN : G ≤ N := hGN (by
    calc (N : ℝ) = N * 1 := (mul_one _).symm
      _ < N * (η * h) := mul_lt_mul_of_pos_left hηh1 hN0
      _ = η * r := by rw [← hNh]; ring)
  have hNB' : NeighborBound μ η C₀ α₀ (r / N) := fun s hs hsh =>
    hNB s hs (hsh.trans (div_le_div_of_nonneg_left hr0.le (by norm_num) hN300))
  have h1 := measure_mean_le hL hη0 hNpos (by rwa [← hh]) (fun ν _ m hD hm hν =>
    hTA μ Q hμ η 8 (r / N) hη0 (by linarith only [hηh]) le_rfl (by rwa [← hh]) hNB'
      ν m hD hm hν) y x
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hh]
  have h2 : 0 ≤ Real.log h := Real.log_nonneg hh1
  have h3 : 1 + Real.log h ≤ g⁻¹ :=
    (add_le_add le_rfl (Real.log_le_log (one_pos.trans_le hh1) hhr)).trans hlogr
  have h4 : 0 < G := by rw [hG]; positivity
  have h5 : (1 + Real.log h) ^ 2 ≤ g⁻¹ ^ 2 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one h2) h3 2
  have h6 : 1156 / (N : ℝ) ^ 2 ≤ 1156 / G ^ 2 :=
    div_le_div_of_nonneg_left (Nat.ofNat_nonneg 1156) (pow_pos h4 2)
      (pow_le_pow_left₀ h4.le hGN 2)
  have h7 : 0 ≤ 1156 / (N : ℝ) ^ 2 := div_nonneg (Nat.ofNat_nonneg 1156) (sq_nonneg _)
  calc CT * ((1 + Real.log h) ^ 2 * (1156 / (N : ℝ) ^ 2))
      ≤ |CT| * (g⁻¹ ^ 2 * (1156 / G ^ 2)) :=
        mul_le_mul (le_abs_self _) (mul_le_mul h5 h6 h7 (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) h7) (abs_nonneg _)
    _ = _ := by rw [hG]; field_simp

end PlanarDrift
