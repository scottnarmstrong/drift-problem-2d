module

public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Flow.AssemblyTwoLengths
public import PlanarDrift.Proofs.Flow.Comparison.Diffusivity
public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Statements.Flow.Series

/-! Proposition 7.13, the two values, §7.7: the assembly from the corrections, (7.26),
(7.31) and the bounds of the modified fields. The side `ℓ` is the odd number
`2 ⌈|κ| log g⁻¹⌉ + 3`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowComparison

/-- The side of the squares. -/
@[expose] noncomputable def side (κ g : ℝ) : ℕ := 2 * ⌈|κ| * Real.log g⁻¹⌉₊ + 3

theorem side_bounds (κ : ℝ) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    Odd (side κ g) ∧ 3 ≤ side κ g ∧ κ * Real.log g⁻¹ ≤ side κ g ∧
      (side κ g : ℝ) ≤ (2 * |κ| + 5) * (1 + Real.log g⁻¹) := by
  have h0 : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg1)
  have h1 := Nat.le_ceil (|κ| * Real.log g⁻¹)
  have h2 := Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg κ) h0)
  have h3 : κ * Real.log g⁻¹ ≤ |κ| * Real.log g⁻¹ := by gcongr; exact le_abs_self κ
  have h4 : (0 : ℝ) ≤ ⌈|κ| * Real.log g⁻¹⌉₊ := Nat.cast_nonneg _
  refine ⟨⟨⌈|κ| * Real.log g⁻¹⌉₊ + 1, by unfold side; ring⟩, by unfold side; omega, ?_, ?_⟩
  · unfold side
    push_cast
    linarith only [h1, h3, h4]
  · unfold side
    push_cast
    linarith only [h2, h0, abs_nonneg κ]

/-- The powers of the side are of the class `Λ`. -/
theorem exists_logs (κ B : ℝ) (C : ℕ) : ∃ L : ℕ, ∀ g : ℝ, 0 < g → g ≤ 1 →
    (side κ g : ℝ) ≤ logs L g ∧ (side κ g : ℝ) ^ C ≤ logs L g ∧
      |B| * (side κ g : ℝ) ^ C ≤ logs L g := by
  set M := 2 * |κ| + 5 with hM
  have hM0 : 0 < M := by positivity
  set A := M + (|B| + 1) * M ^ C with hA
  have hA0 : 0 < A := by positivity
  refine ⟨⌈A⌉₊ + C + 1, fun g hg hg1 => ?_⟩
  have h0 : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg1)
  set x := 1 + Real.log g⁻¹ with hx
  have hx1 : 1 ≤ x := by linarith
  have h1 : (side κ g : ℝ) ≤ M * x := (side_bounds κ hg hg1).2.2.2
  have h2 : (side κ g : ℝ) ^ C ≤ M ^ C * x ^ C := by rw [← mul_pow]; gcongr
  have key : ∀ (y : ℝ) (n : ℕ), 0 ≤ y → y ≤ A → n ≤ ⌈A⌉₊ + C + 1 →
      y * x ^ n ≤ logs (⌈A⌉₊ + C + 1) g := fun y n hy hyA hn => by
    unfold logs
    refine mul_le_mul ?_ (pow_le_pow_right₀ hx1 hn) (by positivity) (by positivity)
    push_cast
    linarith [Nat.le_ceil A, (Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
  have h3 : 0 < M ^ C := by positivity
  have h4 : 0 ≤ |B| * M ^ C := by positivity
  have h5 : A = M + |B| * M ^ C + M ^ C := by rw [hA]; ring
  refine ⟨h1.trans ?_, h2.trans (key _ C h3.le (by linarith) (by omega)), ?_⟩
  · simpa using key M 1 hM0.le (by linarith) (by omega)
  · calc _ ≤ |B| * (M ^ C * x ^ C) := by gcongr
      _ = |B| * M ^ C * x ^ C := by ring
      _ ≤ _ := key _ C h4 (by linarith) (by omega)

/-- The arithmetic of the first value: all quantities are bounded by powers of `h = g⁻¹`. -/
theorem arith_strength {g K l m T P Cs : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hK : 1 ≤ K)
    (hK2 : K ^ 2 ≤ 9 * g⁻¹) (hl0 : 0 ≤ l) (hl : l ≤ g⁻¹) (hm0 : 0 ≤ m) (hm : m ≤ 9 * g⁻¹ ^ 2)
    (hT0 : 0 ≤ T) (hP : 1 ≤ P) (hT : 19 * T ≤ P * g⁻¹) (hs : P * |Cs| * 100 * g ≤ 1) :
    √(g ^ 20 * (2 * (l ^ 2 * m) + g ^ 20) * T) * (Cs * (K ^ 2 + l) ^ 2) ≤ g ^ 3 := by
  have hh : 1 ≤ g⁻¹ := (one_le_inv₀ hg).2 hg1
  have hgh : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have h1 : g ^ 20 * (2 * (l ^ 2 * m) + g ^ 20) ≤ 19 * g ^ 16 := by
    have h2 : l ^ 2 * m ≤ g⁻¹ ^ 2 * (9 * g⁻¹ ^ 2) := by gcongr
    have h3 : g ^ 20 ≤ g⁻¹ ^ 4 := (pow_le_one₀ hg.le hg1).trans (one_le_pow₀ hh)
    calc _ ≤ g ^ 20 * (2 * (g⁻¹ ^ 2 * (9 * g⁻¹ ^ 2)) + g⁻¹ ^ 4) := by gcongr
      _ = 19 * g ^ 16 * (g * g⁻¹) ^ 4 := by ring
      _ = _ := by rw [hgh]; ring
  have h4 : √(g ^ 20 * (2 * (l ^ 2 * m) + g ^ 20) * T) ≤ P * g ^ 7 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ 19 * g ^ 16 * T := by gcongr
      _ = g ^ 16 * (19 * T) := by ring
      _ ≤ g ^ 16 * (P * g⁻¹) := by gcongr
      _ = P * g ^ 15 * (g * g⁻¹) := by ring
      _ = P * (g ^ 14 * g) := by rw [hgh]; ring
      _ ≤ P * (g ^ 14 * P) := by gcongr; linarith
      _ = _ := by ring
  have h5 : (K ^ 2 + l) ^ 2 ≤ (10 * g⁻¹) ^ 2 := by gcongr; linarith
  calc _ ≤ √(g ^ 20 * (2 * (l ^ 2 * m) + g ^ 20) * T) * (|Cs| * (K ^ 2 + l) ^ 2) := by
        gcongr; exact le_abs_self Cs
    _ ≤ P * g ^ 7 * (|Cs| * (10 * g⁻¹) ^ 2) := by gcongr
    _ = P * |Cs| * 100 * g * g ^ 4 * (g * g⁻¹) ^ 2 := by ring
    _ ≤ 1 * g ^ 4 * (g * g⁻¹) ^ 2 := by gcongr
    _ = g * g ^ 3 := by rw [hgh]; ring
    _ ≤ g ^ 3 := mul_le_of_le_one_left (by positivity) hg1

end PlanarDrift.FlowComparison

open PlanarDrift.FlowComparison

namespace PlanarDrift

/-- Proposition 7.13, §7.7. -/
theorem Flow.Comparison.proof_of (hMe : Model.Measurable.Stmt.{0}) (hO : Flow.Observables.Stmt)
    (hCo : Flow.Corrections.Stmt) (hMo : Flow.Modified.Stmt) (hCl : Flow.Close.Stmt)
    (hFa : Flow.Far.Stmt) : Flow.Comparison.Stmt := by
  obtain ⟨κ, N₁, hcl⟩ := hCl
  obtain ⟨C, hco⟩ := hCo
  obtain ⟨ω, w1, w2, w3, w4⟩ := Bg.LatticePartition.proof
  have hω : IsWindow ω := ⟨w1, w2, w3, w4⟩
  obtain ⟨B, hB⟩ := hco ω hω
  obtain ⟨L, hL⟩ := exists_logs κ B C
  obtain ⟨g₁, hg₁, h1⟩ := hcl ω hω L
  obtain ⟨Cm, g₂, hg₂, h2⟩ := hMo L
  obtain ⟨δ₀, CF, c, hδ₀, hc, h3⟩ := hFa
  set c₀ := min c (1 / 200) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc (by norm_num)
  obtain ⟨Cs, h4⟩ := Bg.LatticeSum.proof (c₀ / 2) (by positivity)
  set P := 19 * (|CF| + 1) with hP
  have hP1 : 1 ≤ P := by linarith [abs_nonneg CF]
  -- the conditions on `g`
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ g₁ ∧ g ≤ g₂ ∧ g ≤ δ₀ ∧ g ≤ 1 / 3 ∧
      g ^ (49 / 100 : ℝ) ≤ δ₀ ∧
      logs L g * g ≤ 1 ∧ logs Cm g * g ≤ 1 ∧ logs L g * g ^ (49 / 100 : ℝ) ≤ 1 ∧
      P * |Cs| * 100 * g ≤ 1 := by
    filter_upwards [eventually_le hg₁, eventually_le hg₂, eventually_le hδ₀,
      eventually_le (show (0 : ℝ) < 1 / 3 by norm_num),
      eventually_const_mul_rpow_le 1 (show (0 : ℝ) < 49 / 100 by norm_num) hδ₀,
      eventually_logs_mul_rpow_le L one_pos, eventually_logs_mul_rpow_le Cm one_pos,
      eventually_logs_mul_rpow_le L (show (0 : ℝ) < 49 / 100 by norm_num),
      eventually_const_mul_rpow_le (P * |Cs| * 100) one_pos one_pos]
      with g e1 e2 e3 e4 e5 e6 e7 e8 e9
    simp only [Real.rpow_one, Real.rpow_zero, one_mul] at e5 e6 e7 e8 e9
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  obtain ⟨g₀, hg₀, hev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨L, max N₁ 1, g₀, hg₀, fun g hg => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hev hg
  have hg0 : 0 < g := hg.1
  have hg1 : g ≤ 1 := by linarith
  have hh : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).2 hg1
  obtain ⟨s1, s2, s3, -⟩ := side_bounds κ hg0 hg1
  obtain ⟨l1, l2, l3⟩ := hL g hg0 hg1
  set ℓ := side κ g with hℓ
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one hg0.le hg1 (by norm_num)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  set A := |B| * (ℓ : ℝ) ^ C * ε with hA
  have hA0 : 0 ≤ A := by positivity
  have hle : ∀ x : ℝ, x * g ≤ 1 → x ≤ g⁻¹ := fun x hx => (le_inv_mul_iff₀ hg0).2 (by linarith)
    |>.trans_eq (mul_one _)
  have hR : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ)), IsRange L g σ K ℓ A :=
    fun σ hσ K hK => ⟨⟨hg0, by linarith⟩, hσ, hK, s1, s2, l1, hA0,
      mul_le_mul_of_nonneg_right l3 hε0.le⟩
  refine ⟨ℓ, A, hR, fun μ _ Q a σ hμ ha hσ hAn => ?_⟩
  obtain ⟨D, hD, -, hD'⟩ := hB a σ A ℓ ha hσ hA0 s1 s2
  refine ⟨D, hD, fun K hK R hRf => ?_⟩
  have hK1 : 1 ≤ K := hK.1
  have hK0 : 0 < K := by linarith
  have hr := hR σ hσ K hK
  have hAn1 : IsAnchored μ a σ ε (g ^ N₁) := hAn.mono le_rfl
    (Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (le_max_left _ _))
  have hAn2 : IsAnchored μ a σ δ₀ δ₀ := hAn.mono e5
    ((Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (le_max_right N₁ 1)).trans (by simpa using e3))
  have hDg : ∀ b : Drift, IsGoodCells a b σ ε 0 ℓ → ∀ h,
      (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn := fun b hb =>
    hD' b ε hε0.le ((mul_le_mul_of_nonneg_right l2 hε0.le).trans e8)
      (by rw [hA]; gcongr; exact le_abs_self B) hb
  obtain ⟨q1, q2⟩ := h1 a g σ K A ℓ R D μ Q ha e1 hr s3 hRf hμ hAn1 hD hDg
  obtain ⟨r1, -, r2⟩ := h2 g σ K A ℓ R D e2 hr hRf hD
  have ep : g ^ 40 = (g ^ 20) ^ 2 := by ring
  rw [ep] at q1 q2
  -- the length
  have hK2 : K ^ 2 ≤ 9 * g⁻¹ := by
    have h5 : K ^ 2 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 2 := by gcongr; exact hK.2
    refine h5.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg0.le, ← Real.rpow_neg_one g]
    have := Real.rpow_le_rpow_of_exponent_ge hg0 hg1
      (show (-1 : ℝ) ≤ -(1 / 3) * ((2 : ℕ) : ℝ) by norm_num)
    linarith
  have hlm := hle _ e7
  have hlm0 : 0 ≤ logs Cm g := logs_nonneg hg0 hg1
  set m := logs Cm g * ε * K ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 9 * g⁻¹ ^ 2 := by
    calc m ≤ g⁻¹ * 1 * (9 * g⁻¹) := by rw [hm]; gcongr
      _ = _ := by ring
  have hW : 1 ≤ K ^ 2 + ℓ := le_add_of_le_of_nonneg (one_le_pow₀ hK1) hℓ0
  obtain ⟨t1, t2⟩ := h4 (K ^ 2 + ℓ) 0 hW
  have hF := h3 μ a σ K ha hσ hμ.independent hAn2 hK1 0
  constructor
  · refine (abs_strength_sub_le hO hμ ha hK1 hℓ1 (ε := g ^ 20) (m := m) (T₁ := |CF|)
      (T₂ := logs Cm g) (c := c) (c₀ := c₀) (Cs := Cs) (by positivity) hm0 (abs_nonneg _) hlm0
      hc₀0 (min_le_left _ _) (min_le_right _ _) t1 t2 (q1 0) (r1 0 0).1
      (fun b => ((r1 0 0).2.2 b).1) (r2 μ Q hμ)
      fun z => ⟨(hF z).1, (hF z).2.trans (by gcongr; exact le_abs_self CF)⟩).trans ?_
    refine arith_strength hg0 hg1 hK1 hK2 hℓ0 (hle _ ((mul_le_mul_of_nonneg_right l1 hg0.le).trans
      e6)) hm0 hm1 (by positivity) hP1 ?_ e9
    calc 19 * (|CF| + logs Cm g) ≤ 19 * (|CF| * g⁻¹ + g⁻¹) := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hh
      _ = P * g⁻¹ := by rw [hP]; ring
  · refine (abs_diffusivity_sub_le hMe hO hμ ha hK1 hℓ1 (ε := g ^ 20) (m := m * K) (by positivity)
      q1 q2 fun i => ⟨(r1 0 i).1, (r1 0 i).2.1, fun b => ⟨?_, ?_⟩⟩).trans ?_
    · exact ((r1 0 i).2.2 b).1.trans (le_mul_of_one_le_right hm0 hK1)
    · have h5 := ((r1 0 i).2.2 b).2
      rwa [latticePoint_zero, norm_zero, add_zero] at h5
    · calc 3 * g ^ 20 = 3 * g * g ^ 16 * g ^ 3 := by ring
        _ ≤ 1 * 1 * g ^ 3 := by
            gcongr
            · linarith
            · exact pow_le_one₀ hg0.le hg1
        _ = _ := by ring

end PlanarDrift

end
