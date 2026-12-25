module

public import PlanarDrift.Proofs.Density.AssemblySquares
public import PlanarDrift.Proofs.Density.Averages.Averages
public import PlanarDrift.Proofs.Density.Averages.KernelSum

/-! `Density.PointGauge`, §10.4: the moments of `r 𝐞_r(x)` and `k_r(x)`, from the sum over
the dyadic annuli of `Density.KernelSum` and the moments of the averages and of the density. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.DensAv

/-- Jensen's inequality for a weighted sum. -/
lemma tsum_rpow_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w f : ι → ℝ≥0∞) :
    (∑' i, w i * f i) ^ p ≤ (∑' i, w i) ^ (p - 1) * ∑' i, w i * f i ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 : ∑' i, w i * f i ≤ (∑' i, w i) ^ (1 - p⁻¹) * (∑' i, w i * f i ^ p) ^ p⁻¹ := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hp w f).trans ?_
    have : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
    gcongr <;> exact ENNReal.sum_le_tsum s
  refine (ENNReal.rpow_le_rpow h1 hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']

/-- The moment of a sum over the annuli and the squares. -/
lemma lintegral_rings_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (Z : ℤ → Finset Plane) (w : ℤ → ℝ≥0∞) {F : ℤ → Plane → Ω → ℝ≥0∞}
    (hF : ∀ k ζ, Measurable (F k ζ)) {D : ℝ≥0∞} (hD : ∀ k ζ, ∫⁻ b, F k ζ b ^ p ∂μ ≤ D)
    (hW : ∑' k, w k * (Z k).card ≠ ∞) :
    ∫⁻ b, (∑' k, w k * ∑ ζ ∈ Z k, F k ζ b) ^ p ∂μ ≤ (∑' k, w k * (Z k).card) ^ p * D := by
  have e : ∀ f : ℤ → Plane → ℝ≥0∞, ∑' i : (k : ℤ) × Z k, w i.1 * f i.1 i.2 =
      ∑' k, w k * ∑ ζ ∈ Z k, f k ζ := fun f => by
    rw [ENNReal.tsum_sigma' fun i : (k : ℤ) × Z k => w i.1 * f i.1 i.2]
    refine tsum_congr fun k => ?_
    rw [tsum_fintype, Finset.mul_sum]
    exact Finset.sum_coe_sort (Z k) fun ζ => w k * f k ζ
  set W := ∑' k, w k * ((Z k).card : ℝ≥0∞) with hWd
  have eW : ∑' i : (k : ℤ) × Z k, w i.1 = W := by
    have := e fun _ _ => 1
    simpa using this
  calc _ ≤ ∫⁻ b, W ^ (p - 1) * ∑' i : (k : ℤ) × Z k, w i.1 * F i.1 i.2 b ^ p ∂μ := by
        refine lintegral_mono fun b => ?_
        rw [← e fun k ζ => F k ζ b, ← eW]
        exact tsum_rpow_le hp _ _
    _ = W ^ (p - 1) * ∑' i : (k : ℤ) × Z k, w i.1 * ∫⁻ b, F i.1 i.2 b ^ p ∂μ := by
        have hm : ∀ i : (k : ℤ) × Z k, Measurable fun b => F i.1 i.2 b ^ p := fun i =>
          (hF i.1 i.2).pow_const p
        rw [lintegral_const_mul _ (Measurable.tsum fun i => (hm i).const_mul _),
          lintegral_tsum fun i => ((hm i).const_mul _).aemeasurable]
        simp only [fun i : (k : ℤ) × Z k => lintegral_const_mul (w i.1) (hm i) (μ := μ)]
    _ ≤ W ^ (p - 1) * ∑' i : (k : ℤ) × Z k, w i.1 * D := by
        gcongr with i
        exact hD _ _
    _ = W ^ (p - 1) * W * D := by rw [ENNReal.tsum_mul_right, eW, mul_assoc]
    _ = W ^ p * D := by
        congr 1
        rcases eq_or_ne W 0 with h | h
        · rw [h, mul_zero, ENNReal.zero_rpow_of_pos (by linarith)]
        · nth_rw 2 [← ENNReal.rpow_one W]
          rw [← ENNReal.rpow_add _ _ h hW, sub_add_cancel]

lemma exp_mul_sq_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t / 4)) * (1 + t) ^ 2 ≤ 512 / (1 + t) := by
  have h0 : 0 < 1 + t := by linarith
  have h1 : ((1 + t) / 4) ^ 3 / 6 ≤ Real.exp ((1 + t) / 4) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp ((1 + t) / 4) (by positivity) 3
  have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
    have h3 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    have h4 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 4)]
  have h5 : Real.exp ((1 + t) / 4) = Real.exp (1 / 4) * Real.exp (t / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (-(t / 4)) * Real.exp (t / 4) = 1 := by rw [← Real.exp_add]; simp
  have h7 := Real.exp_pos (-(t / 4))
  have h8 := Real.exp_pos (t / 4)
  rw [le_div_iff₀ h0]
  calc _ = Real.exp (-(t / 4)) * (384 * (((1 + t) / 4) ^ 3 / 6)) := by ring
    _ ≤ Real.exp (-(t / 4)) * (384 * (4 / 3 * Real.exp (t / 4))) := by
        rw [h5] at h1
        have := h1.trans (mul_le_mul_of_nonneg_right h2 h8.le)
        gcongr
    _ = 512 * (Real.exp (-(t / 4)) * Real.exp (t / 4)) := by ring
    _ = 512 := by rw [h6, mul_one]

/-- The sum over the annuli of §10.4; there are at most `C (1 + log r)` annuli with
`1 ≤ s ≤ r`. -/
lemma exists_weight_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    ∑' k : ℤ, ENNReal.ofReal (min 1 (2 ^ k) * (Real.exp (-(2 ^ k / (4 * r))) *
      (1 + 2 ^ k / r) ^ 2)) ≤ ENNReal.ofReal (C * (1 + Real.log r)) := by
  set e : ℤ → ℝ := fun k => (1 / 2) ^ k.natAbs with he
  have he0 : ∀ k, 0 ≤ e k := fun k => by positivity
  have hes : Summable e := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa [he] using summable_geometric_two
  set S := ∑' k, e k with hS
  have hS0 : 0 ≤ S := tsum_nonneg he0
  refine ⟨2048 * S + 1024, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hlog := Real.log_nonneg hr
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hr one_lt_two
  have hn : (n : ℝ) ≤ 2 * Real.log r := by
    have h1 := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow] at h1
    have h2 := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    norm_num at h2
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : HasSum (fun k : ℤ => 1024 * e k) (1024 * S) := hes.hasSum.mul_left _
  have h2 : HasSum (fun k : ℤ => 1024 * e (k - n)) (1024 * S) :=
    ((Equiv.subRight (n : ℤ)).hasSum_iff.2 hes.hasSum).mul_left _
  have h3 : HasSum (fun k : ℤ => if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0)
      (512 * (n + 1)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := Finset.Icc (0 : ℤ) n)
      (f := fun k : ℤ => if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0)
      fun k hk => ite_eq_right hk
    convert h using 1
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [this]
    push_cast
    ring
  have hle : ∀ k : ℤ, min 1 ((2 : ℝ) ^ k) * (Real.exp (-(2 ^ k / (4 * r))) * (1 + 2 ^ k / r) ^ 2) ≤
      1024 * e k + 1024 * e (k - n) + if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0 := by
    intro k
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have ht : (0 : ℝ) < 2 ^ k / r := by positivity
    have h4 := exp_mul_sq_le ht.le
    rw [show (2 : ℝ) ^ k / r / 4 = 2 ^ k / (4 * r) by field_simp] at h4
    have h5 : 512 / (1 + (2 : ℝ) ^ k / r) ≤ 512 := div_le_self (by norm_num) (by linarith)
    have h6 : 0 ≤ Real.exp (-(2 ^ k / (4 * r))) * (1 + (2 : ℝ) ^ k / r) ^ 2 := by positivity
    have i1 := he0 k
    have i2 := he0 (k - n)
    have i3 : (0 : ℝ) ≤ if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0 := by
      split_ifs <;> norm_num
    rcases lt_or_ge k 0 with h | h
    · have h7 : (2 : ℝ) ^ k = e k := by
        rw [he]
        simp only
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      calc _ ≤ (2 : ℝ) ^ k * 512 :=
            mul_le_mul (min_le_right _ _) (h4.trans h5) h6 hk.le
        _ ≤ _ := by rw [h7]; linarith
    · have h8 : min 1 ((2 : ℝ) ^ k) * (Real.exp (-(2 ^ k / (4 * r))) * (1 + 2 ^ k / r) ^ 2) ≤
          512 / (1 + 2 ^ k / r) :=
        (mul_le_of_le_one_left h6 (min_le_left _ _)).trans h4
      rcases le_or_gt k n with h' | h'
      · rw [ite_eq_left (Finset.mem_Icc.2 ⟨h, h'⟩)]
        linarith
      · have h9 : r / 2 ^ k ≤ 2 * e (k - n) := by
          have h10 : e (k - n) = (2 : ℝ) ^ (n : ℤ) / 2 ^ k := by
            rw [he, ← zpow_sub₀ (two_ne_zero' ℝ)]
            simp only
            rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
            congr 1
            omega
          rw [h10, zpow_natCast, ← mul_div_assoc, ← pow_succ']
          gcongr
        have h11 : 512 / (1 + (2 : ℝ) ^ k / r) ≤ 512 * (r / 2 ^ k) := by
          calc _ ≤ 512 / ((2 : ℝ) ^ k / r) := by gcongr; linarith
            _ = _ := by field_simp
        linarith
  calc _ ≤ ∑' k : ℤ, ENNReal.ofReal (1024 * e k + 1024 * e (k - n) +
        if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hle k)
    _ = ENNReal.ofReal (1024 * S + 1024 * S + 512 * (n + 1)) := by
        have h := (h1.add h2).add h3
        rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => ?_) h.summable]
        have i1 := he0 k
        have i2 := he0 (k - n)
        have i3 : (0 : ℝ) ≤ if k ∈ Finset.Icc (0 : ℤ) n then (512 : ℝ) else 0 := by
          split_ifs <;> norm_num
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hS0 hlog]

/-- The moment for one square, §10.4: the inequality of Cauchy–Schwarz. -/
lemma lintegral_square_le {μ : Measure Drift} [IsProbabilityMeasure μ]
    (hC : Model.Continuous.Stmt) {p q η r l : ℝ} (hp : 1 ≤ p) (hq : 4 ≤ q) (hpq : 2 * p ≤ q)
    (hη : 0 < η) (hr : 0 < r) (hl : 0 < l) (z : Plane) {a : Drift → ℝ≥0∞} (ha : Measurable a)
    {G : ℝ≥0∞} (hG : 1 ≤ G)
    (hρ : ∀ x : Plane, ∫⁻ b : Drift, ENNReal.ofReal (density η b r x ^ q) ∂μ ≤ G)
    {c : ℝ≥0∞} (haG : ∫⁻ b, a b ^ (2 * p) ∂μ ≤ c * G) :
    ∫⁻ b : Drift, (a b * (1 + avgNorm 4 z l (density η b r))) ^ p ∂μ ≤
      (c + 2 ^ (2 * p - 1) * 3) * G := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 < q := by linarith
  have hcont := (hC η r hη.le hr).1
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hm := measurable_avgNorm_rpow (f := fun (b : Drift) y => density η b r y) hq0 hl z hcont
  have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq
  have hpt : ∀ b : Drift, (a b * (1 + avgNorm 4 z l (density η b r))) ^ p ≤
      a b ^ (2 * p) + 2 ^ (2 * p - 1) *
        (2 + avgNorm (ENNReal.ofReal q) z l (density η b r) ^ q) := fun b => by
    set n := avgNorm 4 z l (density η b r) with hn
    have hnq : n ≤ avgNorm (ENNReal.ofReal q) z l (density η b r) :=
      eLpNorm_le_eLpNorm_of_exponent_le h4
    have h1 : ∀ x y : ℝ≥0∞, x * y ≤ x ^ (2 : ℝ) + y ^ (2 : ℝ) := fun x y => by
      simp only [ENNReal.rpow_two]
      rcases le_total x y with h | h
      · calc x * y ≤ y * y := by gcongr
          _ = y ^ 2 := (sq y).symm
          _ ≤ _ := le_add_self
      · calc x * y ≤ x * x := by gcongr
          _ = x ^ 2 := (sq x).symm
          _ ≤ _ := le_self_add
    calc _ = a b ^ p * (1 + n) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0
      _ ≤ (a b ^ p) ^ (2 : ℝ) + ((1 + n) ^ p) ^ (2 : ℝ) := h1 _ _
      _ = a b ^ (2 * p) + (1 + n) ^ (2 * p) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm p 2]
      _ ≤ a b ^ (2 * p) + 2 ^ (2 * p - 1) * (1 ^ (2 * p) + n ^ (2 * p)) := by
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
      _ ≤ a b ^ (2 * p) + 2 ^ (2 * p - 1) * (1 + (1 + n ^ q)) := by
          gcongr
          · rw [ENNReal.one_rpow]
          · exact rpow_le_one_add_rpow (by linarith) hpq n
      _ ≤ _ := by
          rw [← add_assoc, one_add_one_eq_two]
          gcongr
  have hmom : ∫⁻ b : Drift, avgNorm (ENNReal.ofReal q) z l (density η b r) ^ q ∂μ ≤ G := by
    refine lintegral_avgNorm_rpow_le (f := fun (b : Drift) y => density η b r y) hq0 hl z hcont
      fun y => ?_
    refine (lintegral_mono fun b => le_of_eq ?_).trans (hρ y)
    have h0 := GaugeLemmas.density_nonneg η b r y
    rw [Real.enorm_eq_ofReal h0, ENNReal.ofReal_rpow_of_nonneg h0 hq0.le]
  calc _ ≤ ∫⁻ b : Drift, (a b ^ (2 * p) + 2 ^ (2 * p - 1) *
        (2 + avgNorm (ENNReal.ofReal q) z l (density η b r) ^ q)) ∂μ := lintegral_mono hpt
    _ = ∫⁻ b, a b ^ (2 * p) ∂μ + 2 ^ (2 * p - 1) *
        (2 + ∫⁻ b : Drift, avgNorm (ENNReal.ofReal q) z l (density η b r) ^ q ∂μ) := by
        rw [lintegral_add_left (ha.pow_const _), lintegral_const_mul _ (hm.const_add _),
          lintegral_add_left measurable_const]
        simp
    _ ≤ c * G + 2 ^ (2 * p - 1) * (2 * G + G) := by
        gcongr
        exact le_mul_of_one_le_right' hG
    _ = _ := by ring

end DensAv

open DensAv

/-- `u.s910.gaugepoint`, §10.4. -/
theorem Density.PointGauge.proof_of (hK : Density.KernelSum.Stmt) (hU : Density.PointUpper.Stmt)
    (hA : Density.Averages.Stmt) (hAv : Density.AverageBound.Stmt) (hC : Model.Continuous.Stmt) :
    Density.PointGauge.Stmt := by
  intro μ _ Q hQ p hp
  have hp0 : 0 ≤ p := by linarith
  have hQ0 := hQ.nondegenerate
  obtain ⟨C, hC0, hK⟩ := hK
  obtain ⟨Cw, hCw, hW⟩ := exists_weight_sum_le
  obtain ⟨C₁', hAv1⟩ := hAv.1
  obtain ⟨C₁, hC₁, hAv1⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (η r : ℝ) (b : Drift) (z : Plane), 0 ≤ η →
      0 < r → averageBound η b r z ≤ C₁ * (η * r) :=
    ⟨|C₁'| + 1, by positivity, fun η r b z hη hr =>
      (hAv1 η r b z hη hr b.measurable_coe b.norm_value_le).2.trans (by
        gcongr; linarith [le_abs_self C₁'])⟩
  set q := max (2 * p) 4 with hq
  have hq4 : 4 ≤ q := le_max_right _ _
  have hpq : 2 * p ≤ q := le_max_left _ _
  obtain ⟨B₁, P₁, hB₁, hA⟩ := hA μ Q hQ (2 * p) (by linarith)
  obtain ⟨B₂, P₂, hB₂, hU⟩ := hU μ Q hQ q (by linarith)
  set B₀ := max B₁ B₂ with hB₀
  have hB₀0 : 0 < B₀ := lt_max_of_lt_left hB₁
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C₁ ^ (2 * p) + 1 + 2 ^ (2 * p - 1) * 3 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * (C * (C * Cw * 2)) ^ p * c := ⟨_, rfl⟩
  refine ⟨B₀ + p + 1, max P₁ P₂, by positivity, ((hA.and hU).and
    ((UnderInduction.of_eventually (P₀ := max P₁ P₂) hQ0
      ((eventually_absorb D (lt_add_one (B₀ + p))).and
      (eventually_le one_pos))).and
      (UnderInduction.of_small (P₀ := max P₁ P₂) one_pos))).mono (by simp) ?_⟩
  rintro Cst P η R - hη hR ⟨⟨hA, hU⟩, hg, hη1⟩ r hr x
  have hr0 : 0 < r := by linarith [hr.1]
  obtain ⟨hg0, hgD, hg1⟩ := hg r
  set g := coupling η Q r with hgd
  set G := ENNReal.ofReal (g ^ (-B₀)) with hGd
  have hG1 : 1 ≤ G := by
    rw [hGd, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1
      (by linarith))
  obtain ⟨Z, hZ, hKr⟩ := hK r hr0
  have hside : ∀ k : ℤ, 0 < side r k := side_pos hr0
  -- the number `𝖬_{s'}` in units of `min(1, s)`
  set m : ℤ → ℝ := fun k => min 1 (2 ^ k) with hm
  have hm0 : ∀ k, 0 < m k := fun k => lt_min one_pos (by positivity)
  set a : ℤ → Plane → Drift → ℝ≥0∞ := fun k ζ b =>
    ENNReal.ofReal (averageBound η b (side r k) (x + ζ) / m k) with ha
  have ham : ∀ k ζ, Measurable (a k ζ) := fun k ζ =>
    ((measurable_averageBound hAv hη.le (hside k) (x + ζ)).div_const _).ennreal_ofReal
  have haM : ∀ k ζ, ∫⁻ b, a k ζ b ^ (2 * p) ∂μ ≤ ENNReal.ofReal (C₁ ^ (2 * p) + 1) * G := by
    intro k ζ
    have h2p : 0 ≤ 2 * p := by linarith
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    rcases le_or_gt 1 ((2 : ℝ) ^ k) with h | h
    · refine le_trans ?_ le_add_self
      have h1 : side r k ≤ R := by
        have := min_le_right ((2 : ℝ) ^ k) r
        have := hr.2
        rw [side]; linarith
      refine (le_of_eq (lintegral_congr fun b => ?_)).trans ((hA (side r k) (hside k) h1
        (x + ζ)).trans ?_)
      · rw [ha]
        simp only [hm, min_eq_left h, div_one]
        rw [ofReal_averageBound_rpow h2p]
      · refine ENNReal.ofReal_le_ofReal ?_
        have h2 := coupling_anti hη hQ0 (side_le hr0 k)
        have h3 := coupling_pos hη hQ0 (side r k)
        calc _ ≤ g ^ (-B₁) := Real.rpow_le_rpow_of_nonpos hg0 h2 (by linarith)
          _ ≤ g ^ (-B₀) := Real.rpow_le_rpow_of_exponent_ge hg0 hg1
              (by linarith [le_max_left B₁ B₂])
    · refine le_trans ?_ le_self_add
      have h1 : ∀ b, a k ζ b ^ (2 * p) ≤ ENNReal.ofReal (C₁ ^ (2 * p)) := fun b => by
        rw [← ENNReal.ofReal_rpow_of_nonneg hC₁.le h2p]
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) h2p
        rw [div_le_iff₀ (hm0 k), hm]
        simp only [min_eq_right h.le]
        have h3 := (hside k).le
        calc _ ≤ C₁ * (η * side r k) := hAv1 η _ b _ hη.le (hside k)
          _ ≤ C₁ * (1 * 2 ^ k) := by gcongr; exact side_le_zpow k
          _ = _ := by rw [one_mul]
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (C₁ ^ (2 * p)) ∂μ := lintegral_mono h1
        _ = ENNReal.ofReal (C₁ ^ (2 * p)) := by simp
        _ ≤ _ := le_mul_of_one_le_right' hG1
  set F : ℤ → Plane → Drift → ℝ≥0∞ := fun k ζ b =>
    a k ζ b * (1 + avgNorm 4 (x + ζ) (3 * side r k) (density η b r)) with hF
  have hcont := (hC η r hη.le hr0).1
  have hFm : ∀ k ζ, Measurable (F k ζ) := fun k ζ => by
    have h1 := measurable_avgNorm (M := 4) (S := 3 * side r k) (x := x + ζ)
      (Φ := fun (b : Drift) y => density η b r y) (by norm_num)
      (by have := hside k; positivity) hcont
    rw [show ENNReal.ofReal 4 = 4 by norm_num] at h1
    exact (ham k ζ).mul (h1.const_add 1)
  have h23 : (2 : ℝ≥0∞) ^ (2 * p - 1) * 3 = ENNReal.ofReal (2 ^ (2 * p - 1) * 3) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos]
    norm_num
  have hFM : ∀ k ζ, ∫⁻ b, F k ζ b ^ p ∂μ ≤ ENNReal.ofReal c * G := fun k ζ => by
    refine (lintegral_square_le hC hp hq4 hpq hη hr0 (by have := hside k; positivity) (x + ζ)
      (ham k ζ) hG1 (fun y => (hU r hr y).trans ?_) (haM k ζ)).trans (le_of_eq ?_)
    · exact ofReal_rpow_neg_mono hg0 hg1 (le_max_right _ _)
    · rw [h23, ← ENNReal.ofReal_add (by positivity) (by positivity), hc]
  -- the weights
  set w : ℤ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (m k * Real.exp (-(2 ^ k / (4 * r)))) with hw
  have hWle : ∑' k, w k * ((Z k).card : ℝ≥0∞) ≤ ENNReal.ofReal (C * Cw * 2 * g⁻¹) := by
    calc _ ≤ ∑' k : ℤ, ENNReal.ofReal C * ENNReal.ofReal (min 1 (2 ^ k) *
          (Real.exp (-(2 ^ k / (4 * r))) * (1 + 2 ^ k / r) ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have := (hm0 k).le
          rw [← ENNReal.ofReal_natCast, hw, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hC0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ m k * Real.exp (-(2 ^ k / (4 * r))) * (C * (1 + 2 ^ k / r) ^ 2) := by
                gcongr; exact hZ k
            _ = _ := by rw [hm]; ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Cw * (1 + Real.log r)) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact hW r hr.1
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hC0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).2 hg1
          have h2 : Real.log r ≤ g⁻¹ := by
            rw [← one_div, le_div_iff₀ hg0, mul_comm]
            exact coupling_mul_log_le hη hQ0 hr.1
          calc _ ≤ C * (Cw * (g⁻¹ + g⁻¹)) := by gcongr
            _ = _ := by ring
  have hX : ∀ b : Drift, ENNReal.ofReal (‖r • residual η b r x‖ + |stream η b r x|) ≤
      ENNReal.ofReal C * ∑' k, w k * ∑ ζ ∈ Z k, F k ζ b := fun b => by
    refine (hKr η b x hη b.measurable_coe b.norm_value_le).trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun k => ?_
    simp only [hw]
    rw [mul_comm (m k), ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [hF, ha, ← mul_assoc, ← ENNReal.ofReal_mul (hm0 k).le, mul_div_cancel₀ _ (hm0 k).ne']
    rfl
  calc _ ≤ ∫⁻ b, 2 * (ENNReal.ofReal C ^ p * (∑' k, w k * ∑ ζ ∈ Z k, F k ζ b) ^ p) ∂μ := by
        refine lintegral_mono fun b => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, two_mul]
        have h1 := norm_nonneg (r • residual η b r x)
        have h2 := abs_nonneg (stream η b r x)
        rw [← ENNReal.ofReal_rpow_of_nonneg h1 hp0, ← ENNReal.ofReal_rpow_of_nonneg h2 hp0]
        gcongr
        · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hX b)
        · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hX b)
    _ = 2 * (ENNReal.ofReal C ^ p * ∫⁻ b, (∑' k, w k * ∑ ζ ∈ Z k, F k ζ b) ^ p ∂μ) := by
        have h1 : Measurable fun b => (∑' k, w k * ∑ ζ ∈ Z k, F k ζ b) ^ p :=
          (Measurable.tsum fun k =>
            (Finset.measurable_fun_sum _ fun ζ _ => hFm k ζ).const_mul _).pow_const p
        rw [lintegral_const_mul _ (h1.const_mul _), lintegral_const_mul _ h1]
    _ ≤ 2 * (ENNReal.ofReal C ^ p * (ENNReal.ofReal (C * Cw * 2 * g⁻¹) ^ p *
        (ENNReal.ofReal c * G))) := by
        gcongr
        refine (lintegral_rings_rpow_le hp Z w hFm hFM
          (hWle.trans_lt ENNReal.ofReal_lt_top).ne).trans ?_
        gcongr
    _ = ENNReal.ofReal (D * g ^ (-(B₀ + p))) := by
        have h1 := inv_pos.2 hg0
        rw [hGd, ENNReal.ofReal_rpow_of_nonneg hC0.le hp0,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ← ENNReal.ofReal_mul hc0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul two_pos.le]
        congr 1
        rw [hD, neg_add, Real.rpow_add hg0, Real.mul_rpow (by positivity) h1.le,
          Real.mul_rpow hC0.le (by positivity), Real.inv_rpow hg0.le, ← Real.rpow_neg hg0.le]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hgD

end PlanarDrift
