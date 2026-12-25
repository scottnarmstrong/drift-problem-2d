module

public import PlanarDrift.Proofs.Residual.LeadingB.CellSums
public import PlanarDrift.Proofs.Residual.LeadingB.Mean
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Proofs.Model.Gauge.Affine
public import PlanarDrift.Proofs.Model.Gauge.Residual
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.Resolvent.Kernel
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Sharp.TestLeading

/-! `Sharp.Test.LeadingMean`, §13.1 (from §11.4): the expectation of `∫f̂·φp` is at most
`C(hδ + g)`. The proof is that of `u.CU.mean` with its last step replaced: the support of `φ` is
any disk, the error of `Residual.Local` is at most `g`, and the main term is at most `C h D` with
`D = (C_* g_{r₀})^{1/2} ≤ δ`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace LeadingMean

open LeadingB

variable {S : Scales} {C M : ℝ} {ω : Plane → ℝ} {ψ : Plane → Plane}

/-- `(C_* g_{r₀})^{1/2} ≤ δ`. -/
private lemma sqrt_le_delta (N : Numbers S 3) (hA : 100 ≤ S.A) :
    √(S.Cst * coupling S.η S.Q S.r₀) ≤ S.δ := by
  have hg := N.g_pos
  have hlog : 1 ≤ Real.log S.g⁻¹ := by
    rw [Real.le_log_iff_exp_le (inv_pos.2 hg)]
    have h1 : (3 : ℝ) ≤ S.g⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hg]
      have := N.small
      linarith
    exact Real.exp_one_lt_three.le.trans h1
  have hC := N.Cst_ge
  have hN : (4 : ℝ) ≤ S.N := by exact_mod_cast N.four_le
  have h2 : √(S.Cst * coupling S.η S.Q S.r₀) ≤ S.Cst * √(S.P * S.g) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (mul_nonneg (by linarith [N.P_ge]) hg.le)]
    have h3 : coupling S.η S.Q S.r₀ ≤ S.P * S.g :=
      N.coupling_le.trans (mul_le_mul_of_nonneg_right (by linarith [N.P_ge]) hg.le)
    have h4 : S.Cst ≤ S.Cst ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans
      (mul_le_mul_of_nonneg_right h4 (mul_nonneg (by linarith [N.P_ge]) hg.le))
  have h5 : (1 : ℝ) ≤ S.A * S.N ^ 2 := by nlinarith
  refine h2.trans ?_
  unfold Scales.δ
  calc S.Cst * √(S.P * S.g) = 1 * (S.Cst * √(S.P * S.g)) * 1 := by ring
    _ ≤ (S.A * S.N ^ 2) * (S.Cst * √(S.P * S.g)) * Real.log S.g⁻¹ := by
        have h6 : 0 ≤ S.Cst * √(S.P * S.g) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        gcongr
    _ = _ := by ring

/-- The numbers in the last step: the error `E` of the local residual and the main term `J`. -/
private lemma arith {g h δ P ρ Kω Bφ D E J q : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (h1 : g ^ (1 / 10 : ℝ) / 2 ≤ h) (h2 : h ≤ g ^ (1 / 10 : ℝ)) (hP : 10 ≤ P) (hρ : 0 ≤ ρ)
    (hKω : 0 ≤ Kω) (hB : 0 ≤ Bφ) (hD0 : 0 ≤ D) (hD : D ≤ δ)
    (hE : |E| ≤ q * (g ^ (P / 5) * (4 * (Kω * Bφ))))
    (hq : q ≤ (2 * (ρ / h + 1) + 1) ^ 2)
    (hJ : |J| ≤ 16 * D * (7 * h ^ 2 * Bφ) * (ρ / h + 2) ^ 2) :
    |h * (E + J)| ≤
      (112 * Bφ * (ρ + 2) ^ 2 + 8 * Kω * Bφ * (2 * ρ + 3) ^ 2 + 1) * (h * δ + g) := by
  have ha : 0 < g ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hg _
  have hh : 0 < h := by linarith
  have hh1 : h ≤ 1 := h2.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  have b1 : |J| ≤ 112 * Bφ * (ρ + 2) ^ 2 * D := by
    have h3 : h * (ρ / h + 2) ≤ ρ + 2 := by
      rw [mul_add, mul_div_cancel₀ _ hh.ne']
      linarith
    have h4 : (h * (ρ / h + 2)) ^ 2 ≤ (ρ + 2) ^ 2 := by
      have : 0 ≤ h * (ρ / h + 2) := by positivity
      gcongr
    refine hJ.trans ?_
    calc _ = 112 * Bφ * D * (h * (ρ / h + 2)) ^ 2 := by ring
      _ ≤ 112 * Bφ * D * (ρ + 2) ^ 2 := by gcongr
      _ = _ := by ring
  have b2 : h * |J| ≤ 112 * Bφ * (ρ + 2) ^ 2 * (h * δ) := by
    calc h * |J| ≤ h * (112 * Bφ * (ρ + 2) ^ 2 * D) := by gcongr
      _ ≤ h * (112 * Bφ * (ρ + 2) ^ 2 * δ) := by gcongr
      _ = _ := by ring
  have b3 : q ≤ (2 * ρ + 3) ^ 2 / h ^ 2 := by
    refine hq.trans ?_
    have e : 2 * (ρ / h + 1) + 1 = (2 * ρ + 3 * h) / h := by field_simp; ring
    rw [e, div_pow]
    gcongr
    linarith
  have b4 : h * |E| ≤ 8 * Kω * Bφ * (2 * ρ + 3) ^ 2 * g := by
    have c1 : g ^ (P / 5) ≤ g * g ^ (1 / 10 : ℝ) := by
      calc g ^ (P / 5) ≤ g ^ (1 + 1 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
        _ = _ := by rw [Real.rpow_add hg, Real.rpow_one]
    have c2 : g ^ (P / 5) ≤ g * (2 * h) :=
      c1.trans (mul_le_mul_of_nonneg_left (by linarith) hg.le)
    have c3 : |E| ≤ (2 * ρ + 3) ^ 2 / h ^ 2 * (g * (2 * h) * (4 * (Kω * Bφ))) := by
      refine hE.trans (mul_le_mul b3 ?_ ?_ (by positivity))
      · exact mul_le_mul_of_nonneg_right c2 (by positivity)
      · exact mul_nonneg (Real.rpow_nonneg hg.le _) (by positivity)
    refine (mul_le_mul_of_nonneg_left c3 hh.le).trans_eq ?_
    field_simp
    ring
  have hδ : 0 ≤ h * δ := mul_nonneg hh.le (hD0.trans hD)
  have hX : 0 ≤ 112 * Bφ * (ρ + 2) ^ 2 := by positivity
  have hY : 0 ≤ 8 * Kω * Bφ * (2 * ρ + 3) ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hh]
  calc h * |E + J| ≤ h * |E| + h * |J| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le
    _ ≤ _ := by
        linarith [mul_nonneg hX hg.le, mul_nonneg hY hδ]

/-- §13.1 for the data `S`. -/
private lemma abs_integral_leading_le (hω : IsLatticeProfile ω) {Kω : ℝ} (hKω : 1 ≤ Kω)
    (hKb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω) (N : Numbers S 3) (hA : 100 ≤ S.A)
    (F : LocalFacts S C) (T : TrueFacts S M) (hG : Gauge.Affine.Stmt) (hμ : IsDriftLaw S.μ S.Q)
    (hloc : ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (S.g ^ (S.P / 5) * B))
    {ρ Bφ : ℝ} (hρ : 0 ≤ ρ) (hφ : IsCkTest 4 1 (Metric.ball 0 ρ) Bφ ψ) :
    |∫ b, S.leading ω b ψ ∂S.μ| ≤
      (112 * Bφ * (ρ + 2) ^ 2 + 8 * Kω * Bφ * (2 * ρ + 3) ^ 2 + 1) * (S.h * S.δ + S.g) := by
  have hg := N.g_pos
  have hg1 := N.g_le_one (by norm_num)
  have hh := N.h_pos
  have hh1 : S.h ≤ 1 := N.h_le.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  have hr0 : 0 < S.r₀ := by linarith [N.one_le_r₀]
  have hη := N.eta_mem.1.le
  set s := near (S.h⁻¹ • (0 : Plane)) (ρ / S.h + 1) with hs
  have hs0 : ∀ z ∉ s, cellFun S ω ψ z = fun _ => 0 := fun z hz =>
    cellFun_eq_zero hω hh hφ.support hz
  have hcell := isCkTest_cellFun hω hKb hφ hh.le one_pos hh1
  set ψh : Plane → Plane := fun y => ψ (S.h • y) with hψh
  obtain ⟨hd1, hd2⟩ := dilate_bound (S := S) hφ hh.le one_pos
  have hd1' : ContDiff ℝ 4 ψh := hd1
  have hsupp : ∀ y, ψh y ≠ 0 → ‖y - 0‖ ≤ ρ / S.h := by
    intro y hy
    have h1 : ‖S.h • y‖ < ρ := by
      simpa using hφ.support (subset_tsupport _ hy)
    rw [norm_smul, Real.norm_of_nonneg hh.le] at h1
    rw [sub_zero, le_div_iff₀ hh]
    linarith
  have hcomp : HasCompactSupport ψh := HasCompactSupport.intro
    (isCompact_closedBall (0 : Plane) (ρ / S.h)) fun y hy => by
      by_contra h'
      exact hy (by simpa [dist_eq_norm] using hsupp y h')
  rw [integral_leading_eq hω F T hs0 hcell]
  obtain ⟨hr, hr2⟩ := second_resolventOp hd1' N.sigma
  have hBφ := IsCkTest.nonneg hφ
  refine arith hg hg1 N.h_ge N.h_le N.P_ge hρ (zero_le_one.trans hKω) hBφ
    (Real.sqrt_nonneg _) (sqrt_le_delta N hA) (q := (s.card : ℝ)) ?_
    (card_near_le (by positivity)) ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ =>
      integral_localInt_sub_le F T hg hloc (hcell z)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · rw [(T.integral_trueInt (hd1'.of_le (by norm_num)) hcomp).2]
    refine abs_integral_periodic_le hω T.continuous_meanField
      (fun k y => meanField_periodic hG hμ T hη hr0 k y) (fun y => meanField_neg hG hμ T hη hr0 y)
      (fun y => ?_) hr (fun y => (hr2 y).trans ?_) (by positivity) (c := 0) fun y hy => ?_
    · exact norm_meanField_le T N.one_le_r₀ (N.ind _ ⟨N.one_le_r₀, le_rfl⟩) y
    · have h2 := hd2 2 (by norm_num) y
      have h4 := hd2 4 le_rfl y
      have h5 : S.h ^ 4 ≤ S.h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
      rw [div_one] at h2 h4
      have h6 := mul_le_mul_of_nonneg_right h5 hBφ
      linarith
    · have h3 : y ∈ tsupport ψh := by
        by_contra h'
        exact hy (resolventOp_eq_zero (hd1'.of_le (by norm_num)) _ h')
      have h4 : tsupport ψh ⊆ Metric.closedBall 0 (ρ / S.h) :=
        closure_minimal (fun y hy => by simpa [dist_eq_norm] using hsupp y hy)
          Metric.isClosed_closedBall
      simpa [dist_eq_norm] using h4 h3

end LeadingMean

open LeadingB LeadingMean in
/-- §13.1: the expectation of `∫f̂·φp` is at most `C(hδ + g)`. -/
theorem Sharp.Test.LeadingMean.proof_of (hpar : Residual.Params.Stmt)
    (hF : Residual.LocalField.Stmt) (hL : Residual.Local.Stmt) (hC : Model.Continuous.Stmt) :
    Sharp.Test.LeadingMean.Stmt := by
  intro ω hω μ _ Q hμ
  have hG : Gauge.Affine.Stmt := Gauge.Affine.proof_of Resolvent.Affine.proof
  have hR : Gauge.Residual.Stmt := Gauge.Residual.proof_of Resolvent.Kernel.proof
  obtain ⟨Kω, hKω, hKb⟩ := exists_profile_bound hω
  obtain ⟨C, -, hF⟩ := localFacts hF
  obtain ⟨A₀, hL⟩ := hL μ Q hμ
  refine ⟨max 100 A₀, fun A hA => ?_⟩
  obtain ⟨P₀, h⟩ := standing_and
    (standing_numbers Residual.SmallPower.proof hpar hμ (by norm_num : (1 : ℝ) ≤ 3)
      ((le_max_left _ _).trans hA)) (hL A ((le_max_right _ _).trans hA))
  refine ⟨P₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨_, η₀, -, hη₀, h⟩ := h Cst P hCst hP
  refine ⟨η₀, hη₀, fun η hη hI φ hφ => ?_⟩
  obtain ⟨ρ, Bφ, hρ0, hBφ, hψ⟩ := SharpBasic.exists_isCkTest hφ unitX
  have hρ := hρ0.le
  have hKω0 : 0 ≤ Kω := zero_le_one.trans hKω
  refine ⟨112 * Bφ * (ρ + 2) ^ 2 + 8 * Kω * Bφ * (2 * ρ + 3) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [SharpBasic.tendsto_two_pow.eventually_ge_atTop
    (max 1 (η ^ (-(2 / 5) : ℝ)))] with n hn
  have h1 : (1 : ℝ) ≤ 2 ^ n := (le_max_left _ _).trans hn
  obtain ⟨N, hloc⟩ := h η hη (2 ^ n) ((le_max_right _ _).trans hn) (hI _ h1) (2 ^ n)
    ⟨le_rfl, by linarith⟩
  have hr0 : 0 < (⟨μ, ‹_›, Q, η, A, Cst, P, 2 ^ n⟩ : Scales).r₀ := by linarith [N.one_le_r₀]
  obtain ⟨M, T⟩ := exists_trueFacts hC hR N.eta_mem.1.le hr0 N.sigma
  exact LeadingMean.abs_integral_leading_le hω hKω hKb N ((le_max_left _ _).trans hA)
    (hF _ N.eta_mem.1 hr0 N.four_le N.δ_nonneg N.sigma) T hG hμ hloc hρ hψ

end PlanarDrift
