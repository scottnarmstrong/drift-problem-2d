module

public import PlanarDrift.Proofs.Flow.ComparisonB.Difference
public import PlanarDrift.Proofs.Flow.ComparisonB.Invert

/-! For `Flow.Close.Stmt`, §7.7: the source at a point near `0`. Here `N` is a polynomial with
`𝖧N = N + θc₀`, `u = 𝖯_θ N`, and `w` is a bounded function which is `u - N - c₀` in the square of
side `ℓ+2`. `Flow.Difference.Stmt` applies to the function `N + c₀ + w`, and no error of the cut-off
remains. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowClose

private theorem isH1_congr {U : Set Plane} (hU : MeasurableSet U) {f f' : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U f p) (e : ∀ x ∈ U, f x = f' x) : IsH1 U f' p := by
  refine ⟨h.memLp.ae_eq ((ae_restrict_iff' hU).2 (.of_forall e)), h.gradMemLp, fun φ hφ i => ?_⟩
  rw [← h.weakGrad φ hφ i]
  exact setIntegral_congr_fun hU fun x hx => by simp only [e x hx]

private theorem weakSol_congr {U : Set Plane} (hU : MeasurableSet U) {η θ : ℝ} {b : Plane → Plane}
    {F f f' : Plane → ℝ} {p : Plane → Plane} (h : IsWeakDriftSol U η b θ F f p)
    (e : ∀ x ∈ U, f x = f' x) : IsWeakDriftSol U η b θ F f' p := by
  intro φ hφ
  rw [← h φ hφ]
  exact setIntegral_congr_fun hU fun x hx => by simp only [e x hx]

/-- The integral of `e^{-c|x|}` times a power is finite. -/
theorem exists_weight_integral {c : ℝ} (hc : 0 < c) : ∃ J : ℝ, 0 ≤ J ∧
    ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(c * ‖x‖)) * (1 + ‖x‖) ^ 4) ≤ ENNReal.ofReal J := by
  set C := (2 / c) ^ 4 * 24 * Real.exp (c / 2)
  have hi := (GaugeLemmas.integrable_exp (a := c / 2) (by positivity)).const_mul C
  refine ⟨∫ x : Plane, C * Real.exp (-(c / 2 * ‖x‖)),
    integral_nonneg fun x => by positivity, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  have ht := norm_nonneg x
  set t := ‖x‖
  have h1 := Real.pow_div_factorial_le_exp (c / 2 * (1 + t)) (by positivity) 4
  have h2 : (1 + t) ^ 4 ≤ (2 / c) ^ 4 * 24 * Real.exp (c / 2 * (1 + t)) := by
    calc (1 + t) ^ 4 = (2 / c) ^ 4 * 24 * ((c / 2 * (1 + t)) ^ 4 / (Nat.factorial 4 : ℕ)) := by
          rw [show (Nat.factorial 4 : ℕ) = 24 from rfl]; push_cast; field_simp
      _ ≤ _ := by gcongr
  calc Real.exp (-(c * t)) * (1 + t) ^ 4
      ≤ Real.exp (-(c * t)) * ((2 / c) ^ 4 * 24 * Real.exp (c / 2 * (1 + t))) := by gcongr
    _ = (2 / c) ^ 4 * 24 * (Real.exp (-(c * t)) * Real.exp (c / 2 * (1 + t))) := by ring
    _ = (2 / c) ^ 4 * 24 * (Real.exp (c / 2) * Real.exp (-(c / 2 * t))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

theorem localDifference_add_const {ω : Plane → ℝ} {ℓ a σ : ℝ} (hℓ : 0 < ℓ) {b : Plane → Plane}
    {h : Plane → ℝ} (hh : IntegrableOn h (openSquare 0 ℓ)) (m : ℝ) (x : Plane) :
    localDifference ω ℓ a σ b (fun y => h y + m) x = localDifference ω ℓ a σ b h x := by
  have hfin := LocalSpace.isFiniteMeasure_restrict (0 : Plane) ℓ
  have hp := Triadic.isProbabilityMeasure_squareMeasure 0 hℓ
  have e : ⨍ y in openSquare 0 ℓ, (h y + m) = (⨍ y in openSquare 0 ℓ, h y) + m := by
    have hi : Integrable h (squareMeasure 0 ℓ) := by
      obtain ⟨c, hc, h1⟩ := LocalSpace.squareMeasure_eq 0 ℓ
      rw [h1]; exact hh.integrable.smul_measure hc
    simp only [LocalSpace.setAverage_eq]
    rw [integral_add hi (integrable_const m)]
    simp
  simp only [localDifference, e, add_sub_add_right_eq_sub]

/-- The source at a point near `0` is exponentially small in `ℓ`. -/
theorem exists_near : ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ ω : Plane → ℝ, IsWindow ω → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (a σ ε K Q c₀ : ℝ) (b : Plane → Plane) (ℓ : ℕ), 0 ≤ a → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    σ ∈ Icc (1 / 2 : ℝ) 2 → Odd ℓ → 3 ≤ ℓ → 1 ≤ K → 0 ≤ ε → (ℓ : ℝ) ^ n * ε ≤ 1 →
    IsGoodCells a b σ ε 0 (ℓ + 2) → ∀ N u w : Plane → ℝ, ContDiff ℝ 1 N → ContDiff ℝ 1 u →
    IsWeakDriftSol univ a b (K ^ 2)⁻¹ (fun x => (K ^ 2)⁻¹ * N x) u (∇ u) → Measurable w →
    (∀ x, |w x| ≤ Q) → |c₀| ≤ Q → (∀ x, |N x| + ‖fderiv ℝ N x‖ ≤ Q * (1 + ‖x‖) ^ 2) →
    (∀ x ∈ openSquare 0 (ℓ + 2), w x = u x - N x - c₀) →
    (∀ x, Integrable N (resolventLaw 0 0 (√σ) x) ∧
      resolventMean 0 0 (√σ) N x = N x + (K ^ 2)⁻¹ * c₀) →
    ∃ f : SourceSpace, ‖f‖ ≤ B * (ℓ : ℝ) ^ n * Real.exp (-(c * ℓ)) * Q ∧
      f.fn =ᵐ[volume] fun x => ω x * (w x - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 (√σ) w x) -
        localDifference ω ℓ a σ b (fun y => N y + (1 - (K ^ 2)⁻¹) * w y) x := by
  obtain ⟨c, n, hc, H⟩ := Flow.Difference.proof
  obtain ⟨J, hJ0, hJ⟩ := exists_weight_integral hc
  refine ⟨c, n + 2, hc, fun ω hω => ?_⟩
  obtain ⟨B₀, hB₀⟩ := H ω hω
  refine ⟨max B₀ 0 * (√(10 * J) + 4), by positivity, fun a σ ε K Q c₀ b ℓ ha hb hb1 hσ hodd hℓ hK hε
    hεℓ hg N u w hN hu hsol hw hwQ hc₀ hNQ hwu hNH => ?_⟩
  have hQ : 0 ≤ Q := (abs_nonneg _).trans hc₀
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := le_trans (by norm_num) hℓ3
  have hσ0 : 0 < σ := one_half_pos.trans_le hσ.1
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
  set θ := (K ^ 2)⁻¹ with hθd
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hK)⟩
  set S := Q * ((√(10 * J) + 4) * (ℓ : ℝ) ^ 2) with hS
  have hS0 : 0 ≤ S := mul_nonneg hQ (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_four)
    (sq_nonneg _))
  have hSJ : Q ^ 2 * (10 * J) ≤ S ^ 2 := by
    have h1 : √(10 * J) ≤ (√(10 * J) + 4) * (ℓ : ℝ) ^ 2 :=
      (le_add_of_nonneg_right zero_le_four).trans
        (le_mul_of_one_le_right (add_nonneg (Real.sqrt_nonneg _) zero_le_four) (one_le_pow₀ hℓ1))
    calc Q ^ 2 * (10 * J) = Q ^ 2 * √(10 * J) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ Q ^ 2 * ((√(10 * J) + 4) * (ℓ : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2) (sq_nonneg Q)
      _ = _ := by rw [hS]; ring
  have hUm := (LocalSpace.isOpen_square 0 (ℓ + 2 : ℝ)).measurableSet
  have hNabs : ∀ x, |N x| ≤ Q * (1 + ‖x‖) ^ 2 := fun x =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hNQ x)
  set u' : Plane → ℝ := fun x => N x + c₀ + w x with hu'
  have hu'm : Measurable u' := (hN.continuous.measurable.add_const _).add hw
  have heq : ∀ x ∈ openSquare 0 (ℓ + 2 : ℝ), u x = u' x := fun x hx => by
    simp only [hu', hwu x hx]; ring
  have hu'b : ∀ x, |u' x| ≤ 3 * (Q * (1 + ‖x‖) ^ 2) := fun x => by
    have h1 : Q ≤ Q * (1 + ‖x‖) ^ 2 :=
      le_mul_of_one_le_right hQ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
    refine (abs_add_three _ _ _).trans ?_
    linarith only [h1, hNabs x, hwQ x, hc₀]
  have hNS : ∀ x ∈ openSquare 0 (ℓ + 2 : ℝ), |N x| + ‖fderiv ℝ N x‖ ≤ S := fun x hx => by
    refine (hNQ x).trans ?_
    have h1 : 1 + ‖x‖ ≤ 2 * ℓ := by linarith only [FlowSeries.norm_le_of_mem hx, hℓ3]
    calc Q * (1 + ‖x‖) ^ 2 ≤ Q * (2 * ℓ) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg x)) h1 2) hQ
      _ = Q * (4 * (ℓ : ℝ) ^ 2) := by ring
      _ ≤ S := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (sq_nonneg _)) hQ
  have hI : ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(c * ‖x‖)) * (u' x ^ 2 + N x ^ 2)) ≤
      ENNReal.ofReal (S ^ 2) := by
    calc _ ≤ ∫⁻ x : Plane, ENNReal.ofReal (Q ^ 2 * 10) *
          ENNReal.ofReal (Real.exp (-(c * ‖x‖)) * (1 + ‖x‖) ^ 4) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg Q) (Nat.ofNat_nonneg 10))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : u' x ^ 2 ≤ (3 * (Q * (1 + ‖x‖) ^ 2)) ^ 2 := sq_le_sq' (by
            linarith only [(abs_le.1 (hu'b x)).1]) (abs_le.1 (hu'b x)).2
          have h2 : N x ^ 2 ≤ (Q * (1 + ‖x‖) ^ 2) ^ 2 := sq_le_sq' (by
            linarith only [(abs_le.1 (hNabs x)).1]) (abs_le.1 (hNabs x)).2
          calc _ ≤ Real.exp (-(c * ‖x‖)) * ((3 * (Q * (1 + ‖x‖) ^ 2)) ^ 2 +
                (Q * (1 + ‖x‖) ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.exp_pos _).le
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (Q ^ 2 * 10) * ENNReal.ofReal J := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = ENNReal.ofReal (Q ^ 2 * (10 * J)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg Q) (Nat.ofNat_nonneg 10)), mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hSJ
  obtain ⟨f, hf1, hf2⟩ := hB₀ a σ ε θ b ℓ ha hb hb1 hσ hθ hodd hℓ hε
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ1 (by omega)) hε).trans hεℓ) hg N u' (∇ u) S
    hS0 hN hu'm hNS hI
    (isH1_congr hUm (LocalSpace.isH1_of_contDiff hu 0 _) heq)
    (weakSol_congr hUm (KilledB.weakSol_mono (subset_univ _) hsol) heq)
  refine ⟨f, hf1.trans ?_, (hf2 _ fun x => rfl).trans (.of_forall fun x => ?_)⟩
  · calc B₀ * (ℓ : ℝ) ^ n * Real.exp (-(c * ℓ)) * S
        ≤ max B₀ 0 * (ℓ : ℝ) ^ n * Real.exp (-(c * ℓ)) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (pow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le) hS0
      _ = _ := by rw [hS]; ring
  · have p2 := KilledB.isProbabilityMeasure_resolventLaw (η := 0) (b := 0)
      Resolvent.Law.proof hsσ measurable_zero (by simp) x
    have iw : Integrable w (resolventLaw 0 0 (√σ) x) :=
      .of_bound hw.aestronglyMeasurable Q (.of_forall hwQ)
    set h' : Plane → ℝ := fun y => N y + (1 - θ) * w y with hh'
    have e0 : (fun y => θ * N y + (1 - θ) * u' y) = fun y => h' y + (1 - θ) * c₀ := by
      funext y; simp only [hu', hh']; ring
    have hloc : IntegrableOn h' (openSquare 0 ℓ) := by
      have hfin := LocalSpace.isFiniteMeasure_restrict (0 : Plane) (ℓ : ℝ)
      exact ((LocalSpace.isH1_of_contDiff hN 0 _).memLp.integrable (by norm_num)).add
        ((Integrable.of_bound hw.aestronglyMeasurable Q (.of_forall hwQ)).const_mul _)
    have e1 := freeMean_eq 0 (√σ) (fun y => h' y + (1 - θ) * c₀) x
    rw [Real.sq_sqrt hσ0.le] at e1
    have e2 : resolventMean 0 0 (√σ) (fun y => h' y + (1 - θ) * c₀) x =
        N x + θ * c₀ + (1 - θ) * resolventMean 0 0 (√σ) w x + (1 - θ) * c₀ := by
      rw [← (hNH x).2]
      have k1 : Integrable (fun y => N y + (1 - θ) * w y) (resolventLaw 0 0 (√σ) x) :=
        (hNH x).1.add (iw.const_mul _)
      have k2 : ∫ y, (N y + (1 - θ) * w y) ∂resolventLaw 0 0 (√σ) x =
          ∫ y, N y ∂resolventLaw 0 0 (√σ) x + (1 - θ) * ∫ y, w y ∂resolventLaw 0 0 (√σ) x := by
        rw [integral_add (hNH x).1 (iw.const_mul _), integral_const_mul]
      simp only [resolventMean, hh']
      rw [integral_add k1 (integrable_const _), k2]
      simp
    have e3 : ∫ y, σ⁻¹ * yukawa σ⁻¹ (x - y) * (θ * N y + (1 - θ) * u' y) =
        ∫ y, σ⁻¹ * yukawa σ⁻¹ (x - y) * (h' y + (1 - θ) * c₀) :=
      integral_congr_ae (.of_forall fun y => by simp only [congrFun e0 y])
    beta_reduce
    rw [e3, e0, localDifference_add_const (zero_lt_one.trans_le hℓ1) hloc, ← e1, e2]
    simp only [hu']
    ring

end PlanarDrift.FlowClose
