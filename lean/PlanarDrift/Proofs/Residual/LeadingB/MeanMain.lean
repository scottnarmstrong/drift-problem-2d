module

public import PlanarDrift.Proofs.Residual.LeadingB.CellSums
public import PlanarDrift.Proofs.Residual.LeadingB.Mean
public import PlanarDrift.Proofs.Closing.Model1

/-! Proof of `u.CU.mean`, §11.4, from Lemma 11.7, `Residual.LocalField` and the symmetries of
the gauge. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace LeadingB

variable {S : Scales} {C K M : ℝ} {ω : Plane → ℝ} {φ ψ : Plane → Plane}

/-- The numbers in the last step of §11.4. -/
private lemma arith_mean {g t h Kω K E q J : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hK : K = 8000 * Kω) (hKω : 1 ≤ Kω) (hKg : K * g ≤ 1) (ht : g ^ (1 / 40 : ℝ) ≤ t)
    (ht1 : t ≤ 1) (h1 : g ^ (1 / 10 : ℝ) / 2 ≤ h) (h2 : h ≤ g ^ (1 / 10 : ℝ)) (hht : h ≤ t)
    {P Q' : ℝ} (hP : 10 ≤ P) (hm : K * Q' * g ^ (1 / 10 : ℝ) ≤ √g * g ^ (1 / 40 : ℝ))
    (hQ : 0 ≤ Q') (hE : |E| ≤ q * (g ^ (P / 5) * (4 * (Kω * 1))))
    (hq : q ≤ (2 * (2 * t / h + 1) + 1) ^ 2)
    (hJ : |J| ≤ 16 * Q' * (7 * (h / t) ^ 2) * (2 * t / h + 2) ^ 2) :
    |h * (E + J)| ≤ √g * t / 2 := by
  have ha : 0 < g ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hg _
  have hh : 0 < h := by linarith
  have ht0 : 0 < t := by linarith
  have hu : 1 ≤ t / h := (one_le_div hh).2 hht
  have hK0 : 0 < K := by linarith
  -- the main term
  have b1 : |J| ≤ 1792 * Q' := by
    refine hJ.trans ?_
    have e : 2 * t / h = 2 * (t / h) := by ring
    have e2 : h / t = (t / h)⁻¹ := (inv_div _ _).symm
    rw [e, e2]
    set u := t / h
    have h3 : (2 * u + 2) ^ 2 ≤ 16 * u ^ 2 := by nlinarith
    calc _ ≤ 16 * Q' * (7 * u⁻¹ ^ 2) * (16 * u ^ 2) := by gcongr
      _ = 1792 * Q' * (u⁻¹ * u) ^ 2 := by ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity)]; ring
  have b2 : h * |J| ≤ √g * t / 4 := by
    calc h * |J| ≤ g ^ (1 / 10 : ℝ) * (1792 * Q') := by gcongr
      _ = 1792 / K * (K * Q' * g ^ (1 / 10 : ℝ)) := by field_simp
      _ ≤ 1792 / K * (√g * g ^ (1 / 40 : ℝ)) := by gcongr
      _ ≤ 1 / 4 * (√g * t) := by
          have h4 : 1792 / K ≤ 1 / 4 := by rw [div_le_iff₀ hK0]; linarith
          have h5 : √g * g ^ (1 / 40 : ℝ) ≤ √g * t := by gcongr
          exact mul_le_mul h4 h5 (by positivity) (by norm_num)
      _ = _ := by ring
  -- the error
  have b3 : q ≤ 49 / h ^ 2 := by
    refine hq.trans ?_
    have e : 2 * (2 * t / h + 1) + 1 ≤ 7 / h := by
      rw [show 2 * (2 * t / h + 1) + 1 = (4 * t + 3 * h) / h by field_simp; ring]
      gcongr
      linarith
    calc _ ≤ (7 / h) ^ 2 := by gcongr
      _ = _ := by rw [div_pow]; norm_num
  have b4 : h * |E| ≤ √g * t / 4 := by
    have c1 : g ^ (P / 5) ≤ g ^ (1 : ℝ) * (√g * g ^ (1 / 40 : ℝ)) * g ^ (1 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg, ← Real.rpow_add hg, ← Real.rpow_add hg]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
    rw [Real.rpow_one] at c1
    calc h * |E| ≤ h * (49 / h ^ 2 * (g * (√g * g ^ (1 / 40 : ℝ)) * g ^ (1 / 10 : ℝ) *
          (4 * (Kω * 1)))) := by gcongr; exact hE.trans (by gcongr)
      _ = 196 * Kω * g * (√g * g ^ (1 / 40 : ℝ)) * (g ^ (1 / 10 : ℝ) / h) := by field_simp; ring
      _ ≤ 196 * Kω * g * (√g * t) * 2 := by
          gcongr
          rw [div_le_iff₀ hh]; linarith
      _ = 392 / 8000 * (K * g) * (√g * t) := by rw [hK]; ring
      _ ≤ 392 / 8000 * 1 * (√g * t) := by gcongr
      _ ≤ _ := by have : 0 ≤ √g * t := by positivity
                  linarith
  rw [abs_mul, abs_of_pos hh]
  calc h * |E + J| ≤ h * (|E| + |J|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- §11.4 for the data `S`. -/
lemma abs_integral_leading_le (hω : IsLatticeProfile ω) {Kω : ℝ} (hKω : 1 ≤ Kω)
    (hKb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω) (N : Numbers S (8000 * Kω))
    (F : LocalFacts S C) (T : TrueFacts S M) (hA : Gauge.Affine.Stmt) (hμ : IsDriftLaw S.μ S.Q)
    (hloc : ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (S.g ^ (S.P / 5) * B))
    {t : ℝ} {x : Plane} (ht : S.g ^ (1 / 40 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hφ : IsCkTest 4 t (Metric.ball x (2 * t)) 1 φ) :
    |∫ b, S.leading ω b φ ∂S.μ| ≤ √S.g * t / 2 := by
  have hg := N.g_pos
  have hg1 := N.g_le_one (by linarith)
  have hh := N.h_pos
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hg _) ht
  have hht : S.h ≤ t := N.h_le.trans
    ((Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)).trans ht)
  have hr0 : 0 < S.r₀ := by linarith [N.one_le_r₀]
  have hη := N.eta_mem.1.le
  set s := near (S.h⁻¹ • x) (2 * t / S.h + 1) with hs
  have hs0 : ∀ z ∉ s, cellFun S ω φ z = fun _ => 0 := fun z hz =>
    cellFun_eq_zero hω hh hφ.support hz
  have hcell := isCkTest_cellFun hω hKb hφ hh.le ht0 hht
  have hφ2 : ContDiff ℝ 2 φ := hφ.contDiff.of_le (by norm_num)
  set φh : Plane → Plane := fun y => φ (S.h • y) with hφh
  obtain ⟨hd1, hd2⟩ := dilate_bound (S := S) hφ hh.le ht0
  have hd1' : ContDiff ℝ 4 φh := hd1
  have hsupp : ∀ y, φh y ≠ 0 → ‖y - S.h⁻¹ • x‖ ≤ 2 * t / S.h := by
    intro y hy
    have h1 : ‖S.h • y - x‖ < 2 * t := by
      simpa [dist_eq_norm] using hφ.support (subset_tsupport _ hy)
    have e : y - S.h⁻¹ • x = S.h⁻¹ • (S.h • y - x) := by
      rw [smul_sub, inv_smul_smul₀ hh.ne']
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_eq_div]
    gcongr
  have hcomp : HasCompactSupport φh := HasCompactSupport.intro
    (isCompact_closedBall (S.h⁻¹ • x) (2 * t / S.h)) fun y hy => by
      by_contra h'
      exact hy (by simpa [dist_eq_norm] using hsupp y h')
  rw [integral_leading_eq hω F T hs0 hcell]
  obtain ⟨hψ, hψ2⟩ := second_resolventOp hd1' N.sigma
  refine arith_mean hg hg1 rfl hKω N.small ht ht1 N.h_ge N.h_le hht N.P_ge N.mean
    (Real.sqrt_nonneg _) (q := (s.card : ℝ)) ?_
    (card_near_le (by positivity)) ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ =>
      integral_localInt_sub_le F T hg hloc (hcell z)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · rw [(T.integral_trueInt (hd1'.of_le (by norm_num)) hcomp).2]
    refine abs_integral_periodic_le hω T.continuous_meanField
      (fun k y => meanField_periodic hA hμ T hη hr0 k y) (fun y => meanField_neg hA hμ T hη hr0 y)
      (fun y => ?_) hψ (fun y => (hψ2 y).trans ?_) (by positivity) (c := S.h⁻¹ • x) fun y hy => ?_
    · refine (norm_meanField_le T N.one_le_r₀ (N.ind _ ⟨N.one_le_r₀, le_rfl⟩) y).trans ?_
      have := N.Cst_ge
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left N.coupling_le (by linarith))
    · have h2 := hd2 2 (by norm_num) y
      have h4 := hd2 4 le_rfl y
      have h5 : (S.h / t) ^ 4 ≤ (S.h / t) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one ht0).2 hht) (by norm_num)
      simp only [mul_one] at h2 h4
      linarith
    · have h3 : y ∈ tsupport φh := by
        by_contra h'
        exact hy (resolventOp_eq_zero (hd1'.of_le (by norm_num)) _ h')
      have h4 : tsupport φh ⊆ Metric.closedBall (S.h⁻¹ • x) (2 * t / S.h) :=
        closure_minimal (fun y hy => by simpa [dist_eq_norm] using hsupp y hy)
          Metric.isClosed_closedBall
      simpa [dist_eq_norm] using h4 h3

end LeadingB

open LeadingB in
/-- `u.CU.mean`, §11.4. -/
theorem Residual.Mean.proof_of (hsp : Residual.SmallPower.Stmt) (hpar : Residual.Params.Stmt)
    (hF : Residual.LocalField.Stmt) (hL : Residual.Local.Stmt)
    (hC : Model.Continuous.Stmt) : Residual.Mean.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨Kω, hKω, hKb⟩ := exists_profile_bound hω
  obtain ⟨C, hC0, hF⟩ := localFacts hF
  obtain ⟨A₀, hL⟩ := hL μ Q hμ
  refine ⟨max 100 A₀, fun A hA' => ?_⟩
  refine standing_mono hμ (standing_and (standing_numbers hsp hpar hμ
    (by linarith : 1 ≤ 8000 * Kω) ((le_max_left _ _).trans hA'))
    (hL A ((le_max_right _ _).trans hA'))) ?_
  rintro S - - hS ⟨N, hloc⟩ t x φ ht ht1 hφ
  have hr0 : 0 < S.r₀ := by linarith [N.one_le_r₀]
  obtain ⟨M, T⟩ := exists_trueFacts hC Gauge.Residual.proof N.eta_mem.1.le hr0 N.sigma
  exact abs_integral_leading_le hω hKω hKb N
    (hF S N.eta_mem.1 hr0 N.four_le N.δ_nonneg N.sigma) T Gauge.Affine.proof hS hloc ht ht1 hφ

end PlanarDrift
