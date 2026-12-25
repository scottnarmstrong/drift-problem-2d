module

public import PlanarDrift.Proofs.Density.ShellB.Weights
public import Mathlib.Probability.Moments.Variance

/-! Second moments in Step 4 of Proposition 9.7, §9.3, in abstract form: the variance of a sum of
variables which are close to variables with a finite range of dependence, and the second moment of
an average over the centre `a`, which is at most the largest variance. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift.DensShellB

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma covariance_le {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {W : ℝ}
    (h1 : Var[X; μ] ≤ W) (h2 : Var[Y; μ] ≤ W) : cov[X, Y; μ] ≤ W := by
  have h := variance_nonneg (X - Y) μ
  rw [variance_sub hX hY] at h
  linarith

lemma variance_add_le {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X + Y; μ] ≤ 2 * Var[X; μ] + 2 * Var[Y; μ] := by
  have h := variance_nonneg (X - Y) μ
  rw [variance_sub hX hY] at h
  rw [variance_add hX hY]
  linarith

omit [IsProbabilityMeasure μ] in
lemma memLp_of_lintegral_sq {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {ε : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal ε) : MemLp X 2 μ := by
  refine (memLp_two_iff_integrable_sq hX).2 ⟨hX.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  exact h.trans_lt ENNReal.ofReal_lt_top

lemma variance_le_of_lintegral_sq {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal ε) : Var[X; μ] ≤ ε := by
  refine (variance_le_expectation_sq hX).trans ?_
  have h1 := (memLp_of_lintegral_sq hX h).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hε] at h
  exact h

/-- The variance of the sum of the octaves, §9.3. -/
lemma variance_sum_le {m : ℕ} {T Z : ℕ → Ω → ℝ} {V ε : ℝ} (hV0 : 0 ≤ V) (hε : 0 ≤ ε)
    (hT : ∀ i < m, MemLp (T i) 2 μ) (hV : ∀ i < m, Var[T i; μ] ≤ V)
    (hZ : ∀ i < m, AEStronglyMeasurable (Z i) μ)
    (hd : ∀ i < m, ∫⁻ ω, ENNReal.ofReal ((T i ω - Z i ω) ^ 2) ∂μ ≤ ENNReal.ofReal ε)
    (hi : ∀ i k, i < m → k < m → i + 4 ≤ k → IndepFun (Z i) (Z k) μ) :
    Var[fun ω => ∑ i ∈ Finset.range m, T i ω; μ] ≤
      28 * m * (V + ε) + 2 * m ^ 2 * ε := by
  have dm : ∀ i < m, MemLp (T i - Z i) 2 μ := fun i h =>
    memLp_of_lintegral_sq ((hT i h).aestronglyMeasurable.sub (hZ i h)) (hd i h)
  have dv : ∀ i < m, Var[T i - Z i; μ] ≤ ε := fun i h =>
    variance_le_of_lintegral_sq ((hT i h).aestronglyMeasurable.sub (hZ i h)) hε (hd i h)
  have zm : ∀ i < m, MemLp (Z i) 2 μ := fun i h => by
    have := (hT i h).sub (dm i h)
    rwa [sub_sub_cancel] at this
  have zv : ∀ i < m, Var[Z i; μ] ≤ 2 * (V + ε) := fun i h => by
    have h1 := variance_add_le (hT i h) (dm i h).neg
    rw [← sub_eq_add_neg, sub_sub_cancel, variance_neg] at h1
    linarith [hV i h, dv i h]
  have hr : ∀ i ∈ Finset.range m, i < m := fun i => Finset.mem_range.1
  have s1 : Var[∑ i ∈ Finset.range m, Z i; μ] ≤ m * (7 * (2 * (V + ε))) := by
    rw [variance_sum' fun i h => zm i (hr i h)]
    refine (Finset.sum_le_card_nsmul _ _ (7 * (2 * (V + ε))) fun i h => ?_).trans_eq (by simp)
    have hc : ∀ k ∈ Finset.range m, cov[Z i, Z k; μ] ≤
        if k ∈ Finset.Ico (i - 3) (i + 4) then 2 * (V + ε) else 0 := fun k hk => by
      split_ifs with hik
      · exact covariance_le (zm i (hr i h)) (zm k (hr k hk)) (zv i (hr i h)) (zv k (hr k hk))
      · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hik
        rcases hik with hik | hik
        · have := (hi k i (hr k hk) (hr i h) (by omega)).covariance_eq_zero (zm k (hr k hk))
            (zm i (hr i h))
          rw [covariance_comm, this]
        · rw [(hi i k (hr i h) (hr k hk) hik).covariance_eq_zero (zm i (hr i h)) (zm k (hr k hk))]
    refine (Finset.sum_le_sum hc).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h7 : (Finset.filter (fun k => k ∈ Finset.Ico (i - 3) (i + 4)) (Finset.range m)).card ≤
        7 := by
      refine (Finset.card_le_card (t := Finset.Ico (i - 3) (i + 4)) fun k hk =>
        (Finset.mem_filter.1 hk).2).trans ?_
      rw [Nat.card_Ico]
      omega
    exact_mod_cast h7
  have s2 : Var[∑ i ∈ Finset.range m, (T i - Z i); μ] ≤ m * (m * ε) := by
    rw [variance_sum' fun i h => dm i (hr i h)]
    refine (Finset.sum_le_card_nsmul _ _ (m * ε) fun i h => ?_).trans_eq (by simp)
    refine (Finset.sum_le_card_nsmul _ _ ε fun k hk => ?_).trans_eq (by simp)
    exact covariance_le (dm i (hr i h)) (dm k (hr k hk)) (dv i (hr i h)) (dv k (hr k hk))
  have e : (fun ω => ∑ i ∈ Finset.range m, T i ω) =
      ∑ i ∈ Finset.range m, Z i + ∑ i ∈ Finset.range m, (T i - Z i) := by
    rw [← Finset.sum_add_distrib]
    funext ω
    simp
  rw [e]
  refine (variance_add_le (memLp_finsetSum' _ fun i h => zm i (hr i h))
    (memLp_finsetSum' _ fun i h => dm i (hr i h))).trans ?_
  nlinarith [s1, s2]

/-! ### Averages over the centre -/

/-- The inequality of Cauchy and Schwarz for a weight `N ≥ 0` with integral two. -/
lemma sq_integral_le {N u : Plane → ℝ} (hN : Integrable N) (hN0 : ∀ a, 0 ≤ N a)
    (h2 : ∫ a, N a = 2) (hu : AEStronglyMeasurable u volume)
    (hi : Integrable fun a => N a * u a ^ 2) :
    Integrable (fun a => N a * |u a|) ∧
      (∫ a, N a * |u a|) ^ 2 ≤ 2 * ∫ a, N a * u a ^ 2 := by
  have i1 : Integrable fun a => N a * |u a| := by
    refine (hN.add hi).mono' (hN.1.mul hu.norm) (.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hN0 a), Pi.add_apply]
    have h1 : |u a| ≤ 1 + u a ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|u a| - 1), abs_nonneg (u a)]
    calc _ ≤ N a * (1 + u a ^ 2) := mul_le_mul_of_nonneg_left h1 (hN0 a)
      _ = _ := by ring
  refine ⟨i1, ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ a, N a * |u a| := ⟨_, rfl⟩
  have h3 : 0 ≤ ∫ a, N a * (|u a| - I / 2) ^ 2 :=
    integral_nonneg fun a => mul_nonneg (hN0 a) (sq_nonneg _)
  have e : ∫ a, N a * (|u a| - I / 2) ^ 2 =
      (∫ a, N a * u a ^ 2) - I * I + (I / 2) ^ 2 * 2 := by
    have e1 : (fun a => N a * (|u a| - I / 2) ^ 2) = fun a =>
        N a * u a ^ 2 - I * (N a * |u a|) + (I / 2) ^ 2 * N a := by
      funext a
      rw [← sq_abs (u a)]
      ring
    have i2 : Integrable fun a => N a * u a ^ 2 - I * (N a * |u a|) := hi.sub (i1.const_mul I)
    rw [e1, integral_add i2 (hN.const_mul _), integral_sub hi (i1.const_mul I),
      integral_const_mul, integral_const_mul, h2, ← hI]
  rw [e] at h3
  rw [← hI]
  nlinarith

variable {ν : Plane → ℝ} {A : Set Plane}

/-- The second moment of `∫ ν(a) S(a) da`, if the variances of `S(a)` are at most `B` and the
integral of the means against `ν` is at most `M`, §9.3. -/
lemma lintegral_sq_average_le (hν : IsWeight ν A) {S : Plane → Ω → ℝ}
    (hS : Measurable fun q : Ω × Plane => S q.2 q.1) {B M D : ℝ} (hB : 0 ≤ B)
    (hL : ∀ a, MemLp (S a) 2 μ) (hV : ∀ a, Var[S a; μ] ≤ B) (hD : ∀ a, |∫ ω, S a ω ∂μ| ≤ D)
    (hM : |∫ a, ν a * ∫ ω, S a ω ∂μ| ≤ M) :
    ∫⁻ ω, ENNReal.ofReal ((∫ a, ν a * S a ω) ^ 2) ∂μ ≤ ENNReal.ofReal (2 * M ^ 2 + 8 * B) := by
  obtain ⟨N, n1, n2, n3, n4, -⟩ := hν.exists_majorant
  have n0 : ∀ a, 0 ≤ N a := fun a => (abs_nonneg _).trans (n4 a)
  obtain ⟨e, he⟩ : ∃ e : Plane → ℝ, e = fun a => ∫ ω, S a ω ∂μ := ⟨_, rfl⟩
  have hem : Measurable e := by
    rw [he]
    exact ((hS.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have ie : Integrable fun a => ν a * e a :=
    hν.integrable hem (fun _ _ => rfl) fun a _ => by rw [he]; exact hD a
  have mf : Measurable fun q : Ω × Plane => ENNReal.ofReal (N q.2 * (S q.2 q.1 - e q.2) ^ 2) :=
    ((n3.measurable.comp measurable_snd).mul
      ((hS.sub (hem.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  -- the integral of the variances
  have key : ∫⁻ ω, (∫⁻ a, ENNReal.ofReal (N a * (S a ω - e a) ^ 2)) ∂μ ≤
      ENNReal.ofReal (2 * B) := by
    rw [lintegral_lintegral_swap mf.aemeasurable]
    calc _ ≤ ∫⁻ a, ENNReal.ofReal (N a) * ENNReal.ofReal B := by
          refine lintegral_mono fun a => ?_
          simp only [ENNReal.ofReal_mul (n0 a)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          have h1 := ofReal_variance (hL a)
          rw [evariance_eq_lintegral_ofReal] at h1
          rw [he]
          exact h1.symm.le.trans (ENNReal.ofReal_le_ofReal (hV a))
      _ = ENNReal.ofReal (2 * B) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal n1 (.of_forall n0), n2,
            ← ENNReal.ofReal_mul two_pos.le]
  have mg : Measurable fun ω => ∫⁻ a, ENNReal.ofReal (N a * (S a ω - e a) ^ 2) :=
    mf.lintegral_prod_right'
  have hfin := ae_lt_top mg (key.trans_lt ENNReal.ofReal_lt_top).ne
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (2 * M ^ 2) +
        4 * ∫⁻ a, ENNReal.ofReal (N a * (S a ω - e a) ^ 2)) ∂μ := by
        refine lintegral_mono_ae (hfin.mono fun ω hω => ?_)
        have mS : Measurable fun a => S a ω := hS.comp (measurable_const.prodMk measurable_id)
        have i1 : Integrable fun a => N a * (S a ω - e a) ^ 2 :=
          ⟨(n3.measurable.mul ((mS.sub hem).pow_const 2)).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (.of_forall fun a =>
              mul_nonneg (n0 a) (sq_nonneg _))).2 hω⟩
        obtain ⟨i2, h2⟩ := sq_integral_le n1 n0 n2 (mS.sub hem).aestronglyMeasurable i1
        simp only [Pi.sub_apply] at i2 h2
        have i3 : Integrable fun a => ν a * (S a ω - e a) :=
          i2.mono' (hν.continuous.measurable.mul (mS.sub hem)).aestronglyMeasurable
            (.of_forall fun a => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (n4 a) (abs_nonneg _))
        have h3 : |∫ a, ν a * (S a ω - e a)| ≤ ∫ a, N a * |S a ω - e a| :=
          norm_integral_le_of_norm_le i2 (.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (n4 a) (abs_nonneg _))
        have h4 : ∫ a, ν a * S a ω = (∫ a, ν a * e a) + ∫ a, ν a * (S a ω - e a) := by
          rw [← integral_add ie i3]; congr 1; funext a; ring
        have h5 : (∫ a, ν a * (S a ω - e a)) ^ 2 ≤ 2 * ∫ a, N a * (S a ω - e a) ^ 2 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans h2
        have h6 : (∫ a, ν a * e a) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs, he]
          exact pow_le_pow_left₀ (abs_nonneg _) hM 2
        have h0 : 0 ≤ ∫ a, N a * (S a ω - e a) ^ 2 :=
          integral_nonneg fun a => mul_nonneg (n0 a) (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun a =>
          mul_nonneg (n0 a) (sq_nonneg _)), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h4]
        nlinarith [sq_nonneg ((∫ a, ν a * e a) - ∫ a, ν a * (S a ω - e a))]
    _ ≤ ENNReal.ofReal (2 * M ^ 2) + 4 * ENNReal.ofReal (2 * B) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ mg]
        gcongr
    _ = _ := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end PlanarDrift.DensShellB
