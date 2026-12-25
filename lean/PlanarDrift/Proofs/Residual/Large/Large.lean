module

public import PlanarDrift.Proofs.Residual.AssemblyScales
public import PlanarDrift.Proofs.Residual.Large.Arith
public import PlanarDrift.Proofs.Residual.Large.Cell
public import PlanarDrift.Proofs.Residual.Params.DBound

/-! `Residual.Large`, (11.17), Step 5 of Lemma 11.10, §11.5: the comparison of `𝐟` with
the leading field at the scales `t ≥ g^{1/40}`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace ResLarge

/-- The numbers of Step 5 for the data `S`; `δ₀` is the constant of l.CU.comparison. -/
structure Regular (S : Scales) (δ₀ : ℝ) : Prop where
  g_pos : 0 < S.g
  g_le : S.g ≤ 1 / 1000
  eta_pos : 0 < S.η
  r_pos : 0 < S.r
  r₀_ge : 1 ≤ S.r₀
  h_pos : 0 < S.h
  r₀_eq : S.h * S.r = S.r₀
  h_small : 4 * S.h ≤ S.g ^ (1 / 40 : ℝ)
  h_ge : max (S.g ^ (S.P / 4)) S.r⁻¹ ≤ S.h
  h_ge' : S.g ^ (S.P / 8) ≤ S.h
  odd_N : Odd S.N
  N_ge : 24 ≤ S.N
  δ_pos : 0 < S.δ
  δ_le : S.δ ≤ 1
  δ_small : S.δ ≤ δ₀
  σ_mem : S.σ ∈ Icc (1 / 2 : ℝ) 2
  u_pos : 0 < coupling S.η S.Q S.r₀
  u_le : coupling S.η S.Q S.r₀ ≤ 2 * S.g
  log_le : 100 * S.P * Real.log (coupling S.η S.Q S.r₀)⁻¹ ≤ S.N

lemma weight_eq {S : Scales} {t : ℝ} (ht : 0 < t) (h : S.g ^ (S.P / 8) ≤ t) : S.weight t = t := by
  rw [Scales.weight, max_eq_left h, ← Real.rpow_add ht]
  norm_num

lemma regular_of {S : Scales} {Cp δ₀ : ℝ}
    (hreg : Residual.IsRegular S Cp (min δ₀ (1 / 1000))) (hδ₀ : 0 < δ₀) (hη : 0 < S.η)
    (hr : 0 < S.r) (hA : 100 ≤ S.A) (hP : 1 ≤ S.P)
    (hsm : 4 * S.g ^ (1 / 40 : ℝ) ≤ 1) : Regular S δ₀ := by
  have hε : 0 < min δ₀ (1 / 1000 : ℝ) := lt_min hδ₀ (by norm_num)
  have hinv : (1000 : ℝ) ≤ (min δ₀ (1 / 1000 : ℝ))⁻¹ := by
    have := inv_anti₀ hε (min_le_right δ₀ (1 / 1000 : ℝ))
    norm_num at this ⊢
    exact this
  have hg := hreg.g_pos
  have hg2 : S.g ≤ 1 / 1000 := hreg.g_le.trans (min_le_right _ _)
  have hg1 : S.g ≤ 1 := hg2.trans (by norm_num)
  have hr₀ : 1000 ≤ S.r₀ := hinv.trans hreg.le_r₀
  have hh : 0 < S.h := div_pos (by linarith only [hr₀]) hr
  have e1 : S.h * S.r = S.r₀ := div_mul_cancel₀ _ hr.ne'
  have q0 : 0 < S.g ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hg _
  have w0 : 0 < S.g ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hg _
  have hle : ∀ p : ℝ, 1 / 8 ≤ p → S.g ^ p ≤ S.h := fun p hp => by
    have h1 : S.g ^ p ≤ S.g ^ (1 / 10 : ℝ) * S.g ^ (1 / 40 : ℝ) := by
      rw [← Real.rpow_add hg]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hp])
    have h2 : S.g ^ (1 / 10 : ℝ) * S.g ^ (1 / 40 : ℝ) ≤ S.g ^ (1 / 10 : ℝ) * (1 / 4) := by
      gcongr; linarith only [hsm]
    linarith only [h1, h2, q0, hreg.le_h]
  have hh4 : S.h ≤ S.g ^ (1 / 40 : ℝ) := hreg.h_le.trans
    (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num))
  have hs1 : max 1 (S.g ^ (S.P / 4) * S.r) ≤ S.r₀ := by
    refine max_le (by linarith only [hr₀]) ?_
    rw [← e1]
    exact mul_le_mul_of_nonneg_right (hle _ (by linarith only [hP])) hr.le
  have hs2 : S.r₀ ≤ S.g ^ (1 / 40 : ℝ) * S.r := by
    rw [← e1]; exact mul_le_mul_of_nonneg_right hh4 hr.le
  obtain ⟨-, hu1, hu2, -, -, -, -, -, hlog⟩ := hreg.lengths _ hs1 hs2
  have hl1 : 1 ≤ Real.log S.g⁻¹ := by linarith only [hinv, hreg.le_log]
  have hN : (24 : ℝ) ≤ S.N := by
    have a1 : (100 : ℝ) * 1 * 1 ≤ S.A * S.P * Real.log S.g⁻¹ := by gcongr
    linarith only [a1, hreg.le_N]
  refine ⟨hg, hg2, hη, hr, by linarith only [hr₀], hh, e1, ?_,
    max_le (hle _ (by linarith only [hP])) ?_, hle _ (by linarith only [hP]), hreg.odd_N,
    by exact_mod_cast hN, hreg.δ_pos,
    (hreg.δ_le.trans (min_le_right _ _)).trans (by norm_num), hreg.δ_le.trans (min_le_left _ _),
    hreg.σ_mem, hg.trans_le hu1, hu2, hlog⟩
  · have h1 : S.g ^ (1 / 10 : ℝ) ≤ S.g ^ (1 / 40 : ℝ) * S.g ^ (1 / 40 : ℝ) := by
      rw [← Real.rpow_add hg]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hsm w0.le
    linarith only [h1, h2, hreg.h_le]
  · rw [inv_le_iff_one_le_mul₀ hr, e1]; linarith only [hr₀]

/-- One good square, §11.5. `D` and `Ψ` are the bounds of (11.16). -/
lemma good_cell (hCA : Residual.CompletionAverage.Stmt) (hC : Model.Continuous.Stmt)
    (hGM : Residual.GoodMeasurable.Stmt) {S : Scales} {δ₀ CF D Ψ : ℝ} (R : Regular S δ₀)
    (hCF0 : 0 < CF)
    (hCF : ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
      (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ s r X b d D → δ ≤ δ₀ →
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, |runningDiffusivity μ η s - σ| ≤ δ →
      ∀ φ : Plane → Plane, IsTestAt 2 0 φ →
        |rhsPair η b r σ X s φ - ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
          CF * δ * (D + δ))
    {b : Drift} {z : Fin 2 → ℤ}
    (hloc : IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b)
    (hag : ∀ᵐ d ∂Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b),
      Drift.AgreeOn (S.haloAt z) b d)
    (hle : S.h ≤ 1) (hD0 : 0 ≤ D) {χ : Plane → Plane} (hχ : IsTestAt 2 (latticePoint z) χ)
    (hint : S.localInt z χ b =
      Drift.localMean S.μ (S.haloAt z) (S.good z) (fun d => S.trueInt χ d) b)
    (hD : ∀ d, IsCompletion S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b d →
      IsAverageBound S.η b S.r S.N S.r₀ (S.r₀ • latticePoint z) D ∧
        |S.rhs b fun w => χ (S.h⁻¹ • w)| ≤ S.h * Ψ) :
    |(S.rhs b fun w => χ (S.h⁻¹ • w)) - S.h * S.localInt z χ b| ≤
      S.h * (CF * S.δ * (D + S.δ) + coupling S.η S.Q S.r₀ ^ 2 * Ψ) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le
    (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  have hr₀ : 0 < S.r₀ := by linarith only [R.r₀_ge]
  have hχ' : IsTestAt 2 0 fun u => χ (latticePoint z + u) := by
    have h1 := Comparison.testAt_scale (l := 2) one_pos (by rwa [mul_one])
    simpa only [one_smul] using h1
  have e1 := rhs_unscale R.r_pos R.h_pos b (latticePoint z) (hχ2.differentiable (by norm_num))
  set Φ := rhsPair S.η b S.r S.σ (S.r₀ • latticePoint z) S.r₀ fun u => χ (latticePoint z + u)
    with hΦ
  have hu1 : coupling S.η S.Q S.r₀ < 1 := by linarith only [R.u_le, R.g_le]
  have h1 := average_compare hCA (μ := S.μ) (U := S.haloAt z) (b := b) (G := S.good z)
    (F := fun d => S.trueInt χ d) (Φ := Φ) (ε := CF * S.δ * (D + S.δ)) (Ψ := Ψ)
    (v := coupling S.η S.Q S.r₀ ^ 2) hag (hGM S.μ S.Q S.η S.P S.δ S.r₀ S.N _ R.eta_pos hr₀).1
    (measurable_trueInt hC R.eta_pos hr₀ hχ2) (sq_nonneg _)
    (pow_lt_one₀ R.u_pos.le hu1 two_ne_zero)
    (mul_nonneg (mul_nonneg hCF0.le R.δ_pos.le) (add_nonneg hD0 R.δ_pos.le)) hloc
    (fun d hd hbd => ?_) (fun d hd hbd => ?_)
  · rw [e1, hint, ← mul_sub, abs_mul, abs_of_pos R.h_pos]
    exact mul_le_mul_of_nonneg_left h1 R.h_pos.le
  · have hcomp : IsCompletion S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b d := ⟨hbd, hd⟩
    rw [trueInt_eq S d (latticePoint z) hχ2]
    refine hCF S.μ S.Q S.η S.P S.N S.δ S.r₀ S.r (S.r₀ • latticePoint z) b d D ?_ R.δ_small S.σ
      R.σ_mem (by rw [Scales.σ, sub_self, abs_zero]; exact R.δ_pos.le) _ hχ'
    exact
      { eta_pos := R.eta_pos
        one_le := R.r₀_ge
        le := by rw [← R.r₀_eq]; exact mul_le_of_le_one_left R.r_pos.le hle
        odd := R.odd_N
        three_le := le_trans (by norm_num) R.N_ge
        delta_pos := R.δ_pos
        delta_le := R.δ_le
        diffusivity := R.σ_mem
        completion := hcomp
        large := R.N_ge
        log_le := R.log_le
        average := (hD d hcomp).1 }
  · have h2 := (hD d ⟨hbd, hd⟩).2
    rw [e1, abs_mul, abs_of_pos R.h_pos] at h2
    exact le_of_mul_le_mul_left h2 R.h_pos

/-- One bad square, §11.5: the seminorm at the dyadic scale in `[4h, 8h)`, and `|ê_z| ≤ δ`. -/
lemma bad_cell {S : Scales} {δ₀ CL a E : ℝ} (R : Regular S δ₀) (ha : 0 ≤ a)
    {b : Drift} (hall : S.AllScales b a) {z : Fin 2 → ℤ} {χ : Plane → Plane}
    (hχ : ∀ l : ℝ, 2 ≤ l → l ≤ 8 → IsTestAt l (latticePoint z) χ) (hh1 : 4 * S.h ≤ 1)
    (hE : Real.exp (‖S.h • latticePoint z‖ / 8) ≤ 2 * E)
    (hint : |S.localInt z χ b| ≤ CL * S.δ) :
    |(S.rhs b fun w => χ (S.h⁻¹ • w)) - S.h * S.localInt z χ b| ≤
      16 * a * S.h * E + S.h * (CL * S.δ) := by
  have hh := R.h_pos
  obtain ⟨m, h1, h2⟩ := ResParams.exists_dyadic (τ := 4 * S.h) (by linarith only [hh]) hh1
  rw [pow_succ] at h1
  have h3 := hχ ((1 / 2 : ℝ) ^ m / S.h) (by rw [le_div_iff₀ hh]; linarith only [h2, hh])
    (by rw [div_le_iff₀ hh]; linarith only [h1])
  have h4 := isTestAt_unscale hh h3
  rw [div_mul_cancel₀ _ hh.ne'] at h4
  have h5 := hall m _ _ h4
  rw [weight_eq (by positivity) (R.h_ge'.trans (by linarith only [h2, hh]))] at h5
  have h6 : a * (1 / 2 : ℝ) ^ m * Real.exp (‖S.h • latticePoint z‖ / 8) ≤
      a * (8 * S.h) * (2 * E) := by
    gcongr; linarith only [h1]
  refine (abs_sub _ _).trans (add_le_add (h5.trans (h6.trans_eq (by ring))) ?_)
  rw [abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hint hh.le

/-- (11.16) for the square `□_z`, in the units of `r₀`. -/
lemma dbound_cell {S : Scales} {δ₀ a lD : ℝ} (R : Regular S δ₀) {b : Drift} {z : Plane}
    (h : IsAverageBound S.η b S.r S.N (S.h * S.r) (S.r • S.h • z)
        (lD * Real.exp (‖S.h • z‖ / 8) * (a * (S.weight S.h / S.h) + S.g)) ∧
      ∀ φ : Plane → Plane, IsTestAt (2 * S.h) (S.h • z) φ →
        |S.rhs b φ| ≤ lD * S.δ * (1 + a) * Real.exp (‖S.h • z‖ / 8) * S.weight S.h)
    {χ : Plane → Plane} (hχ : IsTestAt 2 z χ) :
    IsAverageBound S.η b S.r S.N S.r₀ (S.r₀ • z)
        (lD * Real.exp (‖S.h • z‖ / 8) * (a + S.g)) ∧
      |S.rhs b fun w => χ (S.h⁻¹ • w)| ≤
        S.h * (lD * S.δ * (1 + a) * Real.exp (‖S.h • z‖ / 8)) := by
  obtain ⟨h1, h2⟩ := h
  rw [weight_eq R.h_pos R.h_ge', div_self R.h_pos.ne', mul_one, smul_smul, mul_comm S.r,
    R.r₀_eq] at h1
  refine ⟨h1, (h2 _ (isTestAt_unscale R.h_pos hχ)).trans_eq ?_⟩
  rw [weight_eq R.h_pos R.h_ge']; ring

/-- Step 5 for one realization: `lD` is the number `Λ` of (11.16), and `Y` a common bound of
`Λ`, `δ g^{-1/2}` and `M`. -/
lemma large_of_bounds (hCA : Residual.CompletionAverage.Stmt) (hC : Model.Continuous.Stmt)
    (hGM : Residual.GoodMeasurable.Stmt) {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {Mω : ℝ}
    (hM1 : 1 ≤ Mω) (hMb : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ Mω)
    {S : Scales} {δ₀ CF CL lD Y a : ℝ} (R : Regular S δ₀) (hCF0 : 0 < CF)
    (hCF : ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
      (b d : Drift) (D : ℝ), ComparisonSetting μ Q η P N δ s r X b d D → δ ≤ δ₀ →
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, |runningDiffusivity μ η s - σ| ≤ δ →
      ∀ φ : Plane → Plane, IsTestAt 2 0 φ →
        |rhsPair η b r σ X s φ - ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
          CF * δ * (D + δ))
    (hCL0 : 0 < CL)
    (hCL : ∀ (z : Fin 2 → ℤ) (ψ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      (∀ b, S.localInt z ψ b =
        Drift.localMean S.μ (S.haloAt z) (S.good z) (fun d => S.trueInt ψ d) b) ∧
      ∀ b, |S.localInt z ψ b| ≤ CL * S.δ * B)
    {κ m : ℕ} {b : Drift} (ha : 0 ≤ a) (hall : S.AllScales b a) (hfew : S.FewBad κ m b)
    (hlD0 : 0 ≤ lD) (hlD : lD ≤ Y) (hY : 1 ≤ Y) (hδY : S.δ ≤ Y * √S.g) (hMY : S.M ≤ Y)
    (hhg : S.g ^ (1 / 10 : ℝ) / 2 ≤ S.h) (hhg' : S.h ≤ S.g ^ (1 / 10 : ℝ))
    (hD : ∀ (d : Drift) (x : Plane),
      IsCompletion S.μ S.Q S.η S.P S.N S.δ (S.h * S.r) (S.r • x) b d →
      IsAverageBound S.η b S.r S.N (S.h * S.r) (S.r • x)
          (lD * Real.exp (‖x‖ / 8) * (a * (S.weight S.h / S.h) + S.g)) ∧
        ∀ φ : Plane → Plane, IsTestAt (2 * S.h) x φ →
          |S.rhs b φ| ≤ lD * S.δ * (1 + a) * Real.exp (‖x‖ / 8) * S.weight S.h)
    {t : ℝ} (ht : S.g ^ (1 / 40 : ℝ) ≤ t) (ht1 : t ≤ 1) {x : Plane} (hx : ‖x‖ ≤ S.N)
    {φ : Plane → Plane} (hφ : IsTestAt t x φ) :
    |S.rhs b φ - S.leading ω b φ| ≤
      16 ^ 10 * Mω * (242 * (3 * CF + 8) + 16 + CL) * Y ^ 2 *
        (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * a) * Real.exp (‖x‖ / 8) := by
  have hg := R.g_pos
  have hg1 : S.g ≤ 1 := R.g_le.trans (by norm_num)
  have hh := R.h_pos
  have h4t : 4 * S.h ≤ t := R.h_small.trans ht
  have hc0 : 0 < 16 ^ 10 * Mω := by positivity
  have hN : (24 : ℝ) ≤ S.N := by exact_mod_cast R.N_ge
  have hρ : Continuous (density S.η b S.r) := by
    have h1 := (hC S.η S.r R.eta_pos.le R.r_pos).1
    have h2 := h1.comp (continuous_const.prodMk continuous_id : Continuous fun y : Plane => (b, y))
    exact h2
  -- powers of `g^{1/10}`
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = S.g ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := hqdef ▸ Real.rpow_pos_of_pos hg _
  have hq1 : q ≤ 1 := hqdef ▸ Real.rpow_le_one hg.le hg1 (by norm_num)
  have hqp : ∀ n : ℕ, q ^ n = S.g ^ ((n : ℝ) / 10) := fun n => by
    rw [hqdef, ← Real.rpow_mul_natCast hg.le]; congr 1; ring
  have q5 : √S.g = q ^ 5 := by rw [hqp, Real.sqrt_eq_rpow]; norm_num
  have q6 : S.g ^ (3 / 5 : ℝ) = q ^ 6 := by rw [hqp]; norm_num
  have q10 : S.g = q ^ 10 := by rw [hqp]; norm_num
  rw [q5] at hδY
  rw [← hqdef] at hhg hhg' ⊢
  rw [q6]
  -- the cells
  set E := Real.exp (‖x‖ / 8) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hexp : ∀ z ∈ cells S.h x (2 * t), Real.exp (‖S.h • latticePoint z‖ / 8) ≤ 2 * E := by
    intro z hz
    rw [mem_cells hh] at hz
    have h1 : ‖S.h • latticePoint z‖ ≤ ‖x‖ + 2 := by
      have := norm_le_norm_add_norm_sub' (S.h • latticePoint z) x
      linarith only [this, hz, hx, ht1]
    have h2 : Real.exp (1 / 4) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
      exact this.trans (by norm_num)
    calc _ ≤ Real.exp (1 / 4 + ‖x‖ / 8) := Real.exp_le_exp.2 (by linarith only [h1])
      _ ≤ 2 * E := by rw [Real.exp_add]; gcongr
  have hχ : ∀ z : Fin 2 → ℤ, ∀ l : ℝ, 2 ≤ l → l ≤ 8 →
      IsTestAt l (latticePoint z) fun y => (16 ^ 10 * Mω)⁻¹ • piece ω S.h z φ y :=
    fun z l h1 h2 => isTestAt_piece hω.test.contDiff hω.test.support hM1 hMb hh
      (by linarith only [h4t, hh]) hφ z
      h1 h2
  have hloc : ∀ z : Fin 2 → ℤ, _ := fun z => hCL z _ 1 (by
    have := Comparison.ckTest_of_testAt (hχ z 2 le_rfl (by norm_num)) (by norm_num) (n := 2)
      (by norm_num)
    rwa [show (2 : ℝ) * 2 = 4 by norm_num] at this)
  set X : ℝ := (3 * CF + 8) * (E * Y ^ 2) * (q ^ 5 * (a + q ^ 5)) with hX
  have hX0 : 0 ≤ X := by positivity
  let good : (Fin 2 → ℤ) → Prop := fun z =>
    IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b ∧
      ∀ᵐ d ∂Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b),
        Drift.AgreeOn (S.haloAt z) b d
  rw [rhs_sub_leading hω hρ hh (by linarith only [h4t, hh]) hφ hc0.ne']
  refine (abs_sum_le (cells S.h x (2 * t)) good _ (G := 16 ^ 10 * Mω * (S.h * X))
    (B := 16 ^ 10 * Mω * (16 * a * S.h * E + S.h * (CL * S.δ))) (nF := 121 / S.h ^ 2)
    (nB := S.M) (by positivity) ?_ (fun z hz hzg => ?_) (fun z hz _ => ?_)
    (card_cells_le hh (by linarith only [h4t, ht1]) x (by linarith only [h4t, hh])
      (by linarith only [ht1])) ?_).trans
    (total_arith hq0 hq1 ha hE1 hY hCF0.le hCL0.le R.δ_pos.le hδY hhg hhg' hc0.le hMY hX.le)
  · have := R.δ_pos
    positivity
  · rw [abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have he0 := Real.exp_pos (‖S.h • latticePoint z‖ / 8)
    have hδ0 := R.δ_pos.le
    refine (good_cell hCA hC hGM R hCF0 hCF (D := lD * Real.exp (‖S.h • latticePoint z‖ / 8) *
        (a + S.g)) (Ψ := lD * S.δ * (1 + a) * Real.exp (‖S.h • latticePoint z‖ / 8))
      hzg.1 hzg.2 (by linarith only [h4t, ht1]) (by positivity) (hχ z 2 le_rfl (by norm_num))
      ((hloc z).1 b)
      fun d hd => ?_).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
    · refine (dbound_cell R (hD d _ ?_) (hχ z 2 le_rfl (by norm_num)) :)
      rw [smul_smul, mul_comm S.r, R.r₀_eq]
      exact hd
    · refine good_arith hq0 hq1 ha hE1 hY hCF0.le hδ0 hδY (by positivity) ?_ ?_ (by positivity) ?_
      · rw [← q10]
        have := hexp z hz
        gcongr
      · refine (pow_le_pow_left₀ R.u_pos.le R.u_le 2).trans_eq ?_
        rw [q10]; ring
      · have := hexp z hz
        gcongr
  · rw [abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    exact (bad_cell R ha hall (hχ z) (by linarith only [h4t, ht1]) (hexp z hz)
      (((hloc z).2 b).trans_eq (mul_one _)) :)
  · have hsub : {z : Fin 2 → ℤ | z ∈ cells S.h x (2 * t) ∧ ¬good z} ⊆
        {z | ‖S.h • latticePoint z‖ < 2 * S.N ∧ ¬good z} := fun z hz => by
      have h1 := (mem_cells hh).1 hz.1
      have := norm_le_norm_add_norm_sub' (S.h • latticePoint z) x
      exact ⟨by linarith only [this, h1, hx, ht1, hN], hz.2⟩
    refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub ?_)) hfew.large
    refine (cells S.h 0 (2 * S.N)).finite_toSet.subset fun z hz => ?_
    rw [Finset.mem_coe, mem_cells hh, sub_zero]
    exact hz.1

end ResLarge

open ResLarge in
/-- `u.CU.large`, Step 5 of Lemma 11.10, §11.5, from Lemma 11.6 (i), averaged over the
completions, and (11.16). -/
theorem Residual.Large.proof_of (hF : Flow.Running.Stmt) (hC : Model.Continuous.Stmt)
    (hDB : Residual.DBound.Stmt) (hCF : Residual.ComparisonField.Stmt)
    (hLF : Residual.LocalField.Stmt) (hGM : Residual.GoodMeasurable.Stmt)
    (hCA : Residual.CompletionAverage.Stmt) : Residual.Large.Stmt := by
  intro ω hω μ _ Q hμ C₁ hC₁
  have hQ := hμ.nondegenerate
  obtain ⟨Mω, hM1, hMb⟩ := exists_profile_deriv hω.test.contDiff hω.test.compact
  obtain ⟨δ₀, CF, hδ₀, hCF0, hCF⟩ := hCF
  obtain ⟨CL, hCL0, hCL⟩ := hLF
  obtain ⟨kD, AD, hD⟩ := hDB μ Q hμ C₁ hC₁
  obtain ⟨Cp, -, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  refine ⟨2 * (kD + 3), max AD 100, fun A hA => ?_⟩
  obtain ⟨hAD, hA⟩ := max_le_iff.1 hA
  obtain ⟨PD, hD⟩ := hD A hAD
  obtain ⟨P1, hpar⟩ := hpar A (min δ₀ (1 / 1000)) hA (lt_min hδ₀ (by norm_num))
  refine ⟨max PD (max P1 1), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hPD, hP1, hP⟩ := hP
  obtain ⟨LD, eD, hLD, heD, hD⟩ := hD Cst P hCst hPD
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  obtain ⟨e2, he2, hsm⟩ := exists_eta_of_eventually
    (eventually_const_mul_rpow_le 4 (a := 1 / 40) (ε := 1) (by norm_num) one_pos) hQ
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ,
      L' = LD + A * Cst * (A * P + 2) ^ 2 * √P + A * (A * P + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 16 ^ 10 * Mω * (242 * (3 * CF + 8) + 16 + CL) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨max 1 (c * L' ^ 2), min 1 (min eD (min e1 e2)), le_max_left _ _,
    lt_min one_pos (lt_min heD (lt_min he1 he2)), ?_⟩
  intro η hη R hR hInd r hr κ m b a hdy ha hb hfew hall j x φ hj hx hφ
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, nD, n1, n2⟩ := hη
  have hR1 : 1 ≤ R := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 n0 (by norm_num)).trans hR
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (hR1.trans hr.1)
  have hD := hD η ⟨hη0, nD⟩ R hR hInd r hr
  have hreg := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  have hsm := hsm η ⟨hη0, n2⟩ r
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : coupling η Q r = S.g := by rw [hS]; rfl
  have eη : η = S.η := by rw [hS]
  have eA : A = S.A := by rw [hS]
  have eP : P = S.P := by rw [hS]
  have eC : Cst = S.Cst := by rw [hS]
  have er : r = S.r := by rw [hS]
  rw [eg] at hsm
  rw [← hS] at hD hreg hb hfew hall hj hx ⊢
  rw [eA, eP, eC] at hL'
  rw [eA] at hA
  rw [eP] at hP
  rw [eC] at hCst
  rw [eη] at hη0
  rw [er] at hr0
  clear hS eg eη eA eP eC er hpar hInd hdy
  have hRe := regular_of hreg hδ₀ hη0 hr0 hA hP hsm
  have hl1 : 1 ≤ Real.log S.g⁻¹ := by
    refine le_trans ?_ hreg.le_log
    exact (one_le_inv₀ (lt_min hδ₀ (by norm_num))).2 ((min_le_right _ _).trans (by norm_num))
  have hδl := hreg.δ_le_log hl1 (by linarith only [hA]) (by linarith only [hP])
    (by linarith only [hCst])
  have hN : (S.N : ℝ) ≤ (S.A * S.P + 2) * Real.log S.g⁻¹ := by linarith only [hreg.N_le, hl1]
  set l := Real.log S.g⁻¹ with hl
  have hA0 : 0 ≤ S.A := by linarith only [hA]
  have hP0 : 0 ≤ S.P := by linarith only [hP]
  have hC0 : 0 ≤ S.Cst := by linarith only [hCst]
  have hLD0 : 0 ≤ LD := by linarith only [hLD]
  have p1 : 0 ≤ S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P := by positivity
  have p2 : 0 ≤ S.A * (S.A * S.P + 2) ^ 2 := by positivity
  have hpow : ∀ i ≤ kD + 3, l ^ i ≤ l ^ (kD + 3) := fun i hi => pow_le_pow_right₀ hl1 hi
  have hlk : 1 ≤ l ^ (kD + 3) := one_le_pow₀ hl1
  have hhle : S.h ≤ S.g ^ (1 / 40 : ℝ) := by linarith only [hRe.h_small, hRe.h_pos]
  have key := large_of_bounds hCA hC hGM hω hM1 hMb (Y := L' * l ^ (kD + 3)) (a := a)
    (lD := S.lam kD LD) (t := (1 / 2 : ℝ) ^ j) hRe hCF0 hCF hCL0
    (fun z ψ B hψ => ((hCL S z hη0 (by linarith only [hRe.r₀_ge])
      (le_trans (by norm_num) hRe.N_ge) hRe.δ_pos.le hRe.σ_mem).2.2 ψ B hψ).2)
    ha hall hfew (mul_nonneg hLD0 (by positivity)) ?_ ?_ ?_ ?_ hreg.le_h hreg.h_le
    (fun d x hd => hD b d a S.h x ha hb hall hRe.h_ge hhle hd) hj
    (pow_le_one₀ (by norm_num) (by norm_num)) hx hφ
  · refine key.trans ?_
    have hg := hRe.g_pos
    have e : 16 ^ 10 * Mω * (242 * (3 * CF + 8) + 16 + CL) * (L' * l ^ (kD + 3)) ^ 2 =
        c * L' ^ 2 * l ^ (2 * (kD + 3)) := by rw [hc, pow_mul']; ring
    rw [e, Scales.lam, ← hl]
    gcongr
    exact le_max_right _ _
  · rw [Scales.lam, ← hl]
    exact mul_le_mul (by linarith only [hL', p1, p2]) (hpow _ (by omega)) (by positivity)
      (by linarith only [hL', p1, p2, hLD0])
  · exact one_le_mul_of_one_le_of_one_le (by linarith only [hL', p1, p2, hLD]) hlk
  · refine hδl.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul (by linarith only [hL', p2, hLD0]) (hpow 3 (by omega)) (by positivity)
      (by linarith only [hL', p1, p2, hLD0])
  · calc S.M ≤ S.A * ((S.A * S.P + 2) * l) ^ 2 := by rw [Scales.M]; gcongr
      _ = S.A * (S.A * S.P + 2) ^ 2 * l ^ 2 := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hL', p1, hLD0]) (hpow 2 (by omega)) (by positivity)
        (by linarith only [hL', p1, p2, hLD0])

end PlanarDrift
