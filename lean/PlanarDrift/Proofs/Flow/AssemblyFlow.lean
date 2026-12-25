module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Flow.AssemblyChain
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Flow.Steps
public import PlanarDrift.Statements.Model.Covariance

/-! Assembly of Proposition 4.3 (§7.8) from the values at the length one, the comparison at small
lengths and the comparison over a step. The argument is `Proofs/Flow/AssemblyChain.lean`. -/

public section

open MeasureTheory Set Filter Topology Real

namespace PlanarDrift

theorem Flow.Running.proof_of (h1 : Flow.LengthOne.Stmt) (h2 : Flow.Short.Stmt)
    (h3 : Flow.Step.Stmt) (h4 : PlanarDrift.Running.Stmt) : Flow.Running.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C₀, η₁, hη₁, h1⟩ := h1 μ Q hμ
  obtain ⟨P₁, h2⟩ := h2
  obtain ⟨P₂, h3⟩ := h3
  set k := 4 * π / Q with hk
  have hk0 : 0 < k := by positivity
  set C₁ := |C₀| * (k + k ^ (3 / 2 : ℝ)) with hC₁
  have hC : 0 ≤ C₁ := by positivity
  refine ⟨5 * (C₁ + 1) + 12, max P₁ P₂, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₂, hη₂, h2⟩ := h2 μ Q hμ Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₃, hη₃, h3⟩ := h3 μ Q hμ Cst P hCst ((le_max_right _ _).trans hP)
  obtain ⟨η₄, hη₄, h5⟩ := exists_eta_of_eventually
    (((eventually_le (one_pos)).and
      (eventually_const_mul_rpow_le (C₁ + 11) (a := 3 / 5) (ε := 1 / 4) (by norm_num)
        (by norm_num))).and
      ((eventually_const_mul_rpow_le (C₁ + 1) (a := 2 / 5) (ε := 1 / 4) (by norm_num)
        (by norm_num)).and
      (eventually_const_mul_rpow_le (5 * (C₁ + 1) + 2) (a := 1 / 10) (ε := 1 / 2) (by norm_num)
        (by norm_num)))) hQ
  refine ⟨min (min η₁ η₂) (min η₃ η₄), by positivity, fun η hη R hR hI => ?_⟩
  have hη0 : 0 < η := hη.1
  have hηa : η ≤ η₁ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηb : η ≤ η₂ := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc : η ≤ η₃ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηd : η ≤ η₄ := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set x₀ := (η ^ 2 * Q / (4 * π))⁻¹ with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hg : ∀ t, 1 ≤ t → coupling η Q t = (x₀ + log t)⁻¹ := fun t ht => by
    rw [← coupling_inv ht, inv_inv]
  have hg1 : coupling η Q 1 = x₀⁻¹ := by rw [hg 1 le_rfl, log_one, add_zero]
  have hX : ∀ t, 1 ≤ t → 0 < x₀ + log t := fun t ht => by
    linarith only [hx0, log_nonneg ht]
  have hpow : ∀ t, 1 ≤ t → ∀ p : ℝ, coupling η Q t ^ p = (x₀ + log t) ^ (-p) := fun t ht p => by
    rw [hg t ht, Real.inv_rpow (hX t ht).le, Real.rpow_neg (hX t ht).le]
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := h5 η ⟨hη0, hηd⟩ 1
  rw [hpow 1 le_rfl, log_one, add_zero] at s2 s3 s4
  have hx : 1 ≤ x₀ := by
    rw [hg1] at s1
    exact (inv_le_one₀ hx0).1 s1
  have hη2 : η ^ 2 = k * x₀⁻¹ := by rw [hx₀, hk, inv_inv]; field_simp
  have hη3 : η ^ 3 = k ^ (3 / 2 : ℝ) * x₀ ^ (-(3 / 2) : ℝ) := by
    have e : η ^ 3 = (η ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη0.le, ← Real.rpow_natCast η 3]
      norm_num
    rw [e, hη2, Real.mul_rpow hk0.le (by positivity), Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
  set T := coupling η Q R ^ (-(1 / 4) : ℝ) * R with hT
  have hk32 : 0 < k ^ (3 / 2 : ℝ) := by positivity
  have data : FlowChain.Data C₁ x₀ T (runningDiffusivity μ η)
      (fun t => η ^ 2 * runningStrength μ η t) := by
    obtain ⟨o1, o2⟩ := h1 η ⟨hη0, hηa⟩
    refine ⟨o1.trans ?_, ?_, fun t ht hS => ?_, fun t t' ht hL htT htt' ht' ha => ?_⟩
    · rw [hη2]
      calc C₀ * (k * x₀⁻¹) ≤ |C₀| * (k * x₀⁻¹) := by gcongr; exact le_abs_self _
        _ ≤ |C₀| * ((k + k ^ (3 / 2 : ℝ)) * x₀⁻¹) := by
          gcongr; exact le_add_of_nonneg_right hk32.le
        _ = _ := by rw [hC₁]; ring
    · rw [hg1, hη3] at o2
      refine o2.trans ?_
      calc C₀ * (k ^ (3 / 2 : ℝ) * x₀ ^ (-(3 / 2) : ℝ))
          ≤ |C₀| * (k ^ (3 / 2 : ℝ) * x₀ ^ (-(3 / 2) : ℝ)) := by gcongr; exact le_abs_self _
        _ ≤ |C₀| * ((k + k ^ (3 / 2 : ℝ)) * x₀ ^ (-(3 / 2) : ℝ)) := by
          gcongr; exact le_add_of_nonneg_left hk0.le
        _ = _ := by rw [hC₁]; ring
    · have := h2 η ⟨hη0, hηb⟩ R hR hI t ht (by
        rw [hpow t ht, neg_neg]
        have hXt := hX t ht
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
        rw [mul_pow, ← Real.rpow_natCast ((x₀ + log t) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hXt.le]
        norm_num
        linarith only [hS])
      rwa [hpow t ht, hpow t ht] at this
    · have hXt := hX t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have := h3 η ⟨hη0, hηc⟩ R hR hI t t' (by
        rw [hpow t ht]
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
        rw [mul_pow, ← Real.rpow_natCast ((x₀ + log t) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul hXt.le]
        norm_num
        rw [Real.rpow_neg_one, inv_mul_eq_div, one_le_div hXt]
        exact hL) ht htT htt' ht' ha
      rwa [hpow t ht, hpow t ht, hg t ht] at this
  have hda := FlowChain.diffusivity_one data hx hC s2
  have ha : ∀ t, 1 ≤ t → t ≤ T → runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2 :=
    fun t ht htT => (hda t ht htT).2
  intro s r hs hsr hr
  have hr1 : 1 ≤ r := hs.trans hsr
  have hXs := hX s hs
  have hXr := hX r hr1
  refine ⟨(h4 μ Q η r hμ hη0.le (by linarith only [hr1])).1, ?_, ?_, ?_⟩
  · have := FlowChain.values data hx hC s3 s4 ha r hr1 hr
    rw [hpow r hr1, neg_neg, hg r hr1, inv_inv]
    refine this.trans ?_
    gcongr
    norm_num
  · have := FlowChain.diffusivity data hx ha hs r hr1 hsr hr
    rw [hpow s hs]
    have p1 : 0 < (x₀ + log s) ^ (-(3 / 5) : ℝ) := by positivity
    have p2 : 0 < (x₀ + log r) ^ (-(3 / 5) : ℝ) := by positivity
    have p3 := mul_nonneg hC p1.le
    linarith only [this, p1, p2, p3]
  · have := (hda r hr1 hr).1
    rw [hpow 1 le_rfl, log_one, add_zero]
    have p1 : 0 < x₀ ^ (-(3 / 5) : ℝ) := by positivity
    have p2 : 0 < (x₀ + log r) ^ (-(3 / 5) : ℝ) := by positivity
    have p3 : x₀⁻¹ ≤ x₀ ^ (-(3 / 5) : ℝ) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have p4 : C₁ * x₀⁻¹ ≤ C₁ * x₀ ^ (-(3 / 5) : ℝ) := by gcongr
    have p5 := abs_sub_le (runningDiffusivity μ η r) (runningDiffusivity μ η 1) 1
    have p6 := mul_nonneg hC p1.le
    linarith only [this, p1, p2, p4, p5, p6, data.one_a]

end PlanarDrift
