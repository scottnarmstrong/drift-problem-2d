module

public import PlanarDrift.Proofs.Flow.StepThree.Numbers
public import PlanarDrift.Proofs.Density.Octave.Params
public import PlanarDrift.Statements.Flow.Limit
public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Flow4

/-! `Flow.StepThree.Stmt`, Step 1 in the proof of Proposition 4.4, (7.34), §7.9, in
integrated form: from the proposition "Diffusivity" of the paper and p.flow. -/

public section

open MeasureTheory Set Filter Topology Real

namespace PlanarDrift

/-- `three` in units of the length `n`. -/
private lemma three_units {d f : ℝ → ℝ} {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : ∀ K : ℝ, 0 < K → d K = f (K * n)) : three d (r / n) = three f r := by
  have e1 : r / n / 2 * n = r / 2 := by field_simp
  have e2 : r / n / 4 * n = r / 4 := by field_simp
  simp only [three]
  rw [h _ (by positivity), h _ (by positivity), h _ (by positivity), div_mul_cancel₀ r hn.ne', e1,
    e2]

open StepThree in
/-- Step 1 of the proof of Proposition 4.4, §7.9. -/
theorem Flow.StepThree.proof_of (h1 : Flow.DiffusivityThree.Stmt)
    (h2 : Flow.DiffusivitySharp.Stmt) : Flow.StepThree.Stmt := by
  obtain ⟨C, N, g₀, hg₀, h1⟩ := threeLengths_of Flow.Comparison.proof Flow.FreeBond.proof
    Flow.Coupling.proof h2 h1
  obtain ⟨P₁, h2⟩ := exists_units Flow.Anchor.proof Flow.Units.proof N hg₀
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C₂, P₂, h3⟩ := Flow.Running.proof μ Q hμ
  set B := 2 * |C₂| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + 9 / 16 * (16 * ((4 * B + 1) * (4 * B + 9) + 24)), max P₁ P₂,
    fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, h2⟩ := h2 μ Q hμ Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, h3⟩ := h3 Cst P hCst ((le_max_right _ _).trans hP)
  obtain ⟨η₃, hη₃, h7⟩ := exists_eta_of_eventually
    ((eventually_values C).and (eventually_three C)) hQ
  obtain ⟨η₄, hη₄, h8⟩ := exists_eta_of_eventually
    (((eventually_le (by norm_num : (0 : ℝ) < 1 / 512)).and
      (eventually_const_mul_rpow_le 1 (a := 1 / 12) (ε := 1 / 2) (by norm_num) (by norm_num))).and
    (((eventually_const_mul_rpow_le |C₂| (a := 3 / 5) (ε := 1 / 2) (by norm_num) (by norm_num)).and
      (eventually_const_mul_rpow_le |C₂| (a := 1 / 10) (ε := 1 / 2) (by norm_num)
        (by norm_num))).and
    ((eventually_const_mul_rpow_le_rpow 8 (by norm_num : (11 / 10 : ℝ) < 146 / 100)).and
      ((eventually_const_mul_rpow_le_rpow 32 (by norm_num : (21 / 10 : ℝ) < 211 / 100)).and
      (eventually_const_mul_rpow_le_rpow 8 (by norm_num : (1 / 10 : ℝ) < 48 / 100)))))) hQ
  refine ⟨min η₁ (min η₂ (min η₃ η₄)), by positivity,
    fun η hη R hR hI r r' hr0 hr1 hrR hrr' hr' => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨hηa, hηb, hηc, hηd⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ η₄ := by
    simpa only [le_min_iff] using hη.2
  obtain ⟨⟨u1, -⟩, ⟨-, u3⟩, u4, u5, u6⟩ := h8 η ⟨hη0, hηd⟩ r
  have w2 := (h8 η ⟨hη0, hηd⟩ R).1.2
  have w3 := (h8 η ⟨hη0, hηd⟩ 1).2.1.1
  have run := h3 η ⟨hη0, hηb⟩ R hR hI
  have hr2 : 0 < r := zero_lt_one.trans_le hr1
  -- the diffusivities are in the range
  have dif : ∀ t, 1 ≤ t → t ≤ r → runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2 :=
    fun t t1 t2 => by
      have g1 := coupling_pos hη0 hQ 1
      have := (run t t t1 le_rfl (t2.trans hrR)).2.2.2.trans
        ((mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)).trans w3)
      rw [abs_le] at this
      constructor <;> linarith only [this.1, this.2]
  obtain ⟨n, n1, n2, n3, hgk, k1, k2, k3⟩ := exists_length hη0 hQ hR hr1 hr0 hrR u1 w2
  have n4 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := zero_lt_one.trans_le n4
  have hσ := dif n n4 n2
  have ha := dif r hr1 le_rfl
  obtain ⟨hg, ν, Q', a, hprob, hν, ha0, hA, hval⟩ := h2 η ⟨hη0, hηa⟩ R hI n n1 n3 hσ
  obtain ⟨Z, hZ⟩ := h1 _ hg ν Q' a _ hν ha0 hσ hA
  have g0 := hg.1
  have k0 := coupling_pos hη0 hQ r
  have K4 : r / n ≤ r' / n := by gcongr
  have K5 : r' / n ≤ 2 * (r / n) := by rw [← mul_div_assoc]; gcongr
  obtain ⟨z1, z3, z4⟩ := hZ (r / n) (r' / n) k1 K4 K5 (K5.trans k3)
  obtain ⟨v1, v2⟩ := h7 η ⟨hη0, hηc⟩ n
  have hK3 : r / n ≤ 3 * coupling η Q n ^ (-(1 / 3) : ℝ) := by
    linarith only [k1, k3]
  replace z1 := z1.trans (v1 (r / n) (by linarith only [k1]) hK3).1
  replace z3 := z3.trans (v2 (r / n) k2 hK3).1
  replace z4 := z4.trans (v2 (r / n) k2 hK3).2
  have hr3 : 0 < r' := hr2.trans_le hrr'
  have hKpos : 0 < r / n := by positivity
  rw [three_units n0 hr3 fun K hK => (hval K hK).1, three_units n0 hr2 fun K hK => (hval K hK).1,
    div_div_div_cancel_right₀ n0.ne'] at z4
  simp only [(hval _ hKpos).1, (hval _ hKpos).2, div_mul_cancel₀ _ n0.ne'] at z1 z3
  have p1 := rpow_le_eight g0 hgk (p := 146 / 100) (by norm_num) (by norm_num)
  have p2 := rpow_le_eight g0 hgk (p := 211 / 100) (by norm_num) (by norm_num)
  have p3 := rpow_le_eight g0 hgk (p := 48 / 100) (by norm_num) (by norm_num)
  have hinv := (run r r hr1 le_rfl hrR).2.1
  set k := coupling η Q r with hk
  have τ1 : k ^ (11 / 10 : ℝ) = k * k ^ (1 / 10 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one k]; rw [← Real.rpow_add k0]; norm_num
  have τ2 : k ^ (21 / 10 : ℝ) = k ^ 2 * k ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast k 2, ← Real.rpow_add k0]; norm_num
  have τ3 : k ^ (-(9 / 10) : ℝ) = k⁻¹ * k ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add k0]; norm_num
  rw [τ1] at u4
  rw [τ3] at hinv
  rw [τ2] at u5 ⊢
  have τ4 : k ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one k0.le (u1.trans (by norm_num)) (by norm_num)
  have τ0 : 0 < k ^ (1 / 10 : ℝ) := by positivity
  set τ := k ^ (1 / 10 : ℝ) with hτ
  have hratio : |runningCoupling μ η r / k - 1| ≤ B * τ :=
    ratio_of_inv k0 (abs_nonneg C₂) τ0.le u3 (hinv.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (mul_nonneg (inv_nonneg.2 k0.le) τ0.le)))
  have hq : 4 * π * runningDiffusivity μ η r ^ 2 * runningCoupling μ η r =
      η ^ 2 * runningStrength μ η r := by
    have : runningDiffusivity μ η r ≠ 0 := (lt_of_lt_of_le (by norm_num) ha.1).ne'
    rw [runningCoupling]
    field_simp
  have hrep := replace_strength k0 τ4 hB0 ha hσ (by rw [hq]; exact z1.trans (p1.trans u4))
    (z3.trans (p3.trans u6)) hratio
  have hl0 : 0 ≤ log (r' / r) := log_nonneg ((one_le_div hr2).2 hrr')
  have hl1 : log (r' / r) ≤ 1 := by
    have : log (r' / r) ≤ log 2 :=
      log_le_log (div_pos hr3 hr2) ((div_le_iff₀ hr2).2 hr')
    exact this.trans (FlowChain.log_two_bounds.2.le.trans (by norm_num))
  set X := Z ^ 2 / (8 * π ^ 2 * runningDiffusivity μ η n ^ 3) with hX
  set D := 16 * ((4 * B + 1) * (4 * B + 9) + 24) with hD
  have hD0 : 0 ≤ D := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by linarith only [hB0]) (by linarith only [hB0])) (by norm_num))
  have hl : |(X - 2 * runningDiffusivity μ η r * k ^ 2) * log (r' / r)| ≤ D * (k ^ 2 * τ) := by
    rw [abs_mul, abs_of_nonneg hl0]
    exact (mul_le_mul hrep hl1 hl0 (mul_nonneg hD0 (mul_nonneg (sq_nonneg _) τ0.le))).trans_eq
      (mul_one _)
  clear_value X D τ k
  rw [abs_le] at z4 hl ⊢
  constructor <;> linarith only [z4.1, z4.2, hl.1, hl.2, p2, u5]

end PlanarDrift
