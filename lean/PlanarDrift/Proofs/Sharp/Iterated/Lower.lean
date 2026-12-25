module

public import PlanarDrift.Proofs.Sharp.Iterated.Upper
public import Mathlib.Probability.BorelCantelli

/-! The lower bound in the law of the iterated logarithm for functions which vanish near the origin,
§13.2: the assembly of `Sharp.IteratedLower`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

namespace SharpIterated

/-- The second lemma of Borel and Cantelli for independent variables. -/
lemma ae_frequently_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) (t f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ¬Summable f) (h : ∀ᶠ n in atTop, ENNReal.ofReal (f n) ≤ μ {b | t n ≤ X n b}) :
    ∀ᵐ b ∂μ, ∃ᶠ n in atTop, t n ≤ X n b := by
  have hs : ∀ n, MeasurableSet {b | t n ≤ X n b} := fun n =>
    measurableSet_le measurable_const (hm n)
  have := hi.isProbabilityMeasure
  have hI : iIndepSet (fun n => {b | t n ≤ X n b}) μ := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro s
    exact hi.measure_inter_preimage_eq_mul s (sets := fun n => Ici (t n))
      fun n _ => measurableSet_Ici
  have hsum : ∑' n, μ {b | t n ≤ X n b} = ∞ := by
    by_contra h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine hf ((summable_nat_add_iff N).1 ?_)
    have h2 := (ENNReal.summable_toReal h1).comp_injective (add_left_injective N)
    refine h2.of_nonneg_of_le (fun n => hf0 _) fun n => ?_
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hN (n + N) (by lia))
  have h1 := measure_limsup_eq_one hs hI hsum
  have h2 : MeasurableSet (limsup (fun n => {b | t n ≤ X n b}) atTop) :=
    MeasurableSet.measurableSet_limsup hs
  filter_upwards [(prob_compl_eq_zero_iff h2).2 h1 |> compl_mem_ae_iff.2] with b hb
  rw [compl_compl] at hb
  exact mem_limsup_iff_frequently_mem.1 hb

/-- The sum of `g` over the powers of `2^m` diverges. -/
lemma not_summable_coupling {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) (m j : ℕ) {c : ℝ} (hc : 0 < c) :
    ¬Summable fun k : ℕ => c * coupling η Q (2 ^ (m * (j + k))) := by
  intro h
  have hl := Real.log_pos one_lt_two
  set a := (η ^ 2 * Q / (4 * Real.pi))⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set K := a + m * (j + 1) * Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  have h1 : Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ)) := by
    refine (h.mul_left (K / c)).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    have h2 := coupling_two_pow_pos hη hQ (m * (j + k))
    have h3 : (coupling η Q (2 ^ (m * (j + k))))⁻¹ ≤ K * ((k + 1 : ℕ) : ℝ) := by
      rw [inv_coupling_two_pow, ← ha, hK]
      push_cast
      have h4 : (0 : ℝ) ≤ a * k := by positivity
      have h5 : (0 : ℝ) ≤ m * j * k * Real.log 2 := by positivity
      have h6 : (0 : ℝ) ≤ m * Real.log 2 := by positivity
      linarith
    rw [inv_le_iff_one_le_mul₀ h2] at h3
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ _ := h3
      _ = _ := by field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h1)

/-- `g^{α²} e^{-2λ} ≥ c g` for `α < 1`. -/
lemma lower_prob {g α : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hα : α ^ 2 < 1) :
    Real.exp (-(2 * α ^ 2 / (1 - α ^ 2))) / 6 * g ≤
      g ^ (α ^ 2) * Real.exp (-(2 * (α * √(2 * Real.log g⁻¹)))) / 6 := by
  have hL : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg1)
  set x := √(2 * Real.log g⁻¹) with hx
  have hx2 : x ^ 2 = 2 * Real.log g⁻¹ := Real.sq_sqrt (by positivity)
  have hs : 0 < 1 - α ^ 2 := by linarith
  have h1 : 2 * (α * x) ≤ (1 - α ^ 2) * Real.log g⁻¹ + 2 * α ^ 2 / (1 - α ^ 2) := by
    have h2 : 0 ≤ ((1 - α ^ 2) * x - 2 * α) ^ 2 / (2 * (1 - α ^ 2)) := by positivity
    have e : ((1 - α ^ 2) * x - 2 * α) ^ 2 / (2 * (1 - α ^ 2)) =
        (1 - α ^ 2) * (x ^ 2 / 2) - 2 * (α * x) + 2 * α ^ 2 / (1 - α ^ 2) := by
      field_simp
      ring
    rw [e, hx2] at h2
    linarith
  have h2 : g = Real.exp (-Real.log g⁻¹) := by rw [Real.log_inv, neg_neg, Real.exp_log hg]
  rw [Real.rpow_def_of_pos hg, ← Real.exp_add, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  nth_rw 1 [h2]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_inv] at h1 ⊢
  linarith

end SharpIterated

open SharpFrame SharpIterated in
/-- The lower bound in Lemma 13.2, §13.2. -/
theorem Sharp.IteratedLower.proof_of (hT : Sharp.Tails.Stmt) (hV : Sharp.MainVariance.Stmt)
    (hO : Sharp.Omitted.Stmt) (hF : Sharp.FarScales.Stmt) : Sharp.IteratedLower.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨A₁, hT⟩ := hT ω hω μ Q hμ
  obtain ⟨A₂, hV⟩ := hV ω hω μ Q hμ
  obtain ⟨A₃, hO⟩ := hO ω hω μ Q hμ
  obtain ⟨A₄, hF⟩ := hF ω hω μ Q hμ
  refine ⟨max (max A₁ A₂) (max A₃ A₄), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (atAll_and (hT A hA.1.1) (hV A hA.1.2))
    (atAll_and (hO A hA.2.1) (hF A hA.2.2))) ?_
  rintro Cst P η - hη - ⟨⟨hT, hV⟩, hO, hF⟩ ahom hah φ c hφ hc hφ0
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hah0 : 0 ≤ ahom := ge_of_tendsto' hah fun r => by
    unfold runningDiffusivity; positivity
  have hD0 : ∀ n : ℕ, 0 ≤ (S (2 ^ n)).D := fun n => Real.sqrt_nonneg _
  rcases eq_zero_or_pos hφ with h0 | hpos
  · refine .of_forall fun b ε hε => (Eventually.of_forall fun n => ?_).frequently
    refine le_trans ?_ (abs_nonneg _)
    simp only [h0]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hD0 n)
    simp [hε.le]
  obtain ⟨ρ, hρ⟩ := exists_radius hφ.compact
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have hg0 : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝 0) := tendsto_coupling η Q
  have hL := tendsto_log_inv η Q
  have hvar := hV ahom hah φ ρ hφ hρ
  obtain ⟨m, j, hm, hmeas, hind⟩ := hF φ ρ c hφ hρ hc hφ0
  have hinj : Tendsto (fun k : ℕ => m * (j + k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_add_left k j).trans (Nat.le_mul_of_pos_left _ hm))
      tendsto_id
  have hα : ∀ i : ℕ, 0 < 1 - 1 / ((i : ℝ) + 2) ∧ 1 - 1 / ((i : ℝ) + 2) < 1 := fun i => by
    have h1 : 1 / ((i : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have h2 : 0 < 1 / ((i : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hbc : ∀ i : ℕ, ∀ᵐ b ∂μ, ∃ᶠ n : ℕ in atTop,
      ((1 - 1 / ((i : ℝ) + 2)) * √(2 * Real.log (S (2 ^ n)).g⁻¹) - 2) *
        √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤ (S (2 ^ n)).mainSum ω φ ρ b := fun i => by
    have h1 := ae_frequently_ge hmeas hind
      (fun k => ((1 - 1 / ((i : ℝ) + 2)) * √(2 * Real.log (S (2 ^ (m * (j + k)))).g⁻¹) - 2) *
        √Var[(S (2 ^ (m * (j + k)))).mainSum ω φ ρ; μ])
      (fun k => Real.exp (-(2 * (1 - 1 / ((i : ℝ) + 2)) ^ 2 /
        (1 - (1 - 1 / ((i : ℝ) + 2)) ^ 2))) / 6 * coupling η Q (2 ^ (m * (j + k))))
      (fun k => mul_nonneg (by positivity) (hg _).le)
      (not_summable_coupling hη hμ.nondegenerate m j (by positivity)) ?_
    · exact h1.mono fun b hb => hinj.frequently hb
    · have h2 := (hT ahom hah φ ρ hφ hρ hpos _ ⟨(hα i).1, (hα i).2.trans one_lt_two⟩).and
        (hg0.eventually_le_const one_pos)
      refine (hinj.eventually h2).mono fun k h3 => ?_
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3.1.2
      exact lower_prob (hg _) h3.2 (pow_lt_one₀ (hα i).1.le (hα i).2 two_ne_zero)
  filter_upwards [ae_all_iff.2 hbc, (hO φ ρ hφ hρ).1] with b h1 h2 ε hε
  set G := √(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have hsq : Tendsto (fun n : ℕ => √(2 * (Var[(S (2 ^ n)).mainSum ω φ ρ; μ] / (S (2 ^ n)).g)))
      atTop (𝓝 G) := by
    rw [hG, ← sqrt_limit hah0]
    exact (hvar.const_mul 2).sqrt
  obtain ⟨i, hi⟩ : ∃ i : ℕ, G - ε / 4 < (1 - 1 / ((i : ℝ) + 2)) * G := by
    obtain ⟨i, hi⟩ := exists_nat_gt (4 * G / ε)
    refine ⟨i, ?_⟩
    rw [div_lt_iff₀ hε] at hi
    have : 1 / ((i : ℝ) + 2) * G < ε / 4 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- `2 v ≤ ε/2 D`
  have hsmall : ∀ᶠ n : ℕ in atTop,
      2 * √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤ ε / 2 * (S (2 ^ n)).D := by
    filter_upwards [hL.eventually_ge_atTop ((4 * (G + 1) / ε) ^ 2),
      hsq.eventually_le_const (lt_add_one G)] with n h3 h4
    have hgn := hg n
    have e : √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤ (G + 1) * √(S (2 ^ n)).g := by
      have h5 : √(Var[(S (2 ^ n)).mainSum ω φ ρ; μ] / (S (2 ^ n)).g) ≤ G + 1 := by
        refine le_trans (Real.sqrt_le_sqrt ?_) h4
        exact le_mul_of_one_le_left (div_nonneg (variance_nonneg _ _) hgn.le) one_le_two
      rwa [Real.sqrt_div' _ hgn.le, div_le_iff₀ (Real.sqrt_pos.2 hgn)] at h5
    have h6 : 4 * (G + 1) / ε ≤ √(Real.log (S (2 ^ n)).g⁻¹) := Real.le_sqrt_of_sq_le h3
    rw [div_le_iff₀ hε] at h6
    have h7 : (S (2 ^ n)).D = √(S (2 ^ n)).g * √(Real.log (S (2 ^ n)).g⁻¹) :=
      Real.sqrt_mul hgn.le _
    have h8 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (S (2 ^ n)).g)
    rw [h7]
    linarith
  refine ((h1 i).and_eventually ((h2 (ε / 4) (by positivity)).and
    ((hL.eventually_ge_atTop 1).and (hsmall.and ((hsq.const_mul
      (1 - 1 / ((i : ℝ) + 2))).eventually_const_le hi))))).mono ?_
  rintro n ⟨h3, h4, h5, h6, h7⟩
  rw [sub_mul, level_eq (hg n)] at h3
  have hD : (S (2 ^ n)).D = √((S (2 ^ n)).g * Real.log (S (2 ^ n)).g⁻¹) := rfl
  have h8 := sqrt_le_D (hg n) h5
  rw [← hD] at h3 h8
  have h9 := mul_le_mul_of_nonneg_right h7 (hD0 n)
  have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ ε / 4 by positivity)
  have h11 := (abs_le.1 h4).1
  have h12 := le_abs_self ((S (2 ^ n)).testSum ω φ b)
  rw [sub_mul] at h9 ⊢
  linarith

end PlanarDrift
