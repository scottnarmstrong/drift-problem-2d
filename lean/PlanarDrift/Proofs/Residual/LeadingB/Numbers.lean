module

public import PlanarDrift.Proofs.Residual.AssemblyScales

/-! The bookkeeping of powers of `g` for `u.CU.covtail`, `u.CU.mean`, `u.CU.bernstein` and
Lemma 11.9, §11.4, from `Residual.Params` and `Residual.SmallPower`. The number `K` is any
constant of the law. -/

public section

open MeasureTheory Set

namespace PlanarDrift.LeadingB

/-- The inequalities between the parameters which are used below. -/
structure Numbers (S : Scales) (K : ℝ) : Prop where
  eta_mem : S.η ∈ Ioc (0 : ℝ) 1
  one_le_r : 1 ≤ S.r
  one_le_r₀ : 1 ≤ S.r₀
  r₀_le : S.r₀ ≤ S.r
  g_pos : 0 < S.g
  small : K * S.g ≤ 1
  P_ge : 10 ≤ S.P
  Cst_ge : 1 ≤ S.Cst
  sigma : S.σ ∈ Icc (1 / 2 : ℝ) 2
  four_le : 4 ≤ S.N
  N_le : (S.N : ℝ) ≤ S.n
  δ_nonneg : 0 ≤ S.δ
  δ_le : K * S.δ ≤ S.g ^ (-(1 / 200) : ℝ) * √S.g
  h_ge : S.g ^ (1 / 10 : ℝ) / 2 ≤ S.h
  h_le : S.h ≤ S.g ^ (1 / 10 : ℝ)
  /-- `𝒮(r₀)`, which suffices for the use of Proposition 4.3 and Proposition 4.5 at the length `r₀`.
-/
  ind : Induction S.μ S.Q S.η S.Cst S.P S.r₀
  coupling_le : coupling S.η S.Q S.r₀ ≤ 2 * S.g
  mean : K * √(S.Cst * (2 * S.g)) * S.g ^ (1 / 10 : ℝ) ≤ √S.g * S.g ^ (1 / 40 : ℝ)
  tail : K * Real.exp (-(K⁻¹ * S.g ^ (-(1 / 20) : ℝ))) ≤ S.g ^ (4 * S.P)

variable {S : Scales} {K : ℝ}

lemma Numbers.g_le_one (h : Numbers S K) (hK : 1 ≤ K) : S.g ≤ 1 := by
  nlinarith [h.small, h.g_pos]

lemma Numbers.h_pos (h : Numbers S K) : 0 < S.h :=
  lt_of_lt_of_le (by have := Real.rpow_pos_of_pos h.g_pos (1 / 10); positivity) h.h_ge

lemma Numbers.n_ge (S : Scales) : S.g ^ (-(1 / 100) : ℝ) ≤ S.n := Nat.le_ceil _

lemma Numbers.n_le (h : Numbers S K) (hK : 1 ≤ K) : (S.n : ℝ) ≤ 2 * S.g ^ (-(1 / 100) : ℝ) := by
  have h1 : 1 ≤ S.g ^ (-(1 / 100) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.g_pos (h.g_le_one hK) (by norm_num)
  have h2 : (S.n : ℝ) < S.g ^ (-(1 / 100) : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- `log r₀ ≤ g⁻¹`, §11.4. -/
lemma Numbers.r₀_le_exp (h : Numbers S K) (hQ : 0 < S.Q) : S.r₀ ≤ Real.exp S.g⁻¹ := by
  have hr : 0 < S.r := by linarith [h.one_le_r]
  have e : S.g⁻¹ = (S.η ^ 2 * S.Q / (4 * Real.pi))⁻¹ + Real.log S.r := by
    rw [Scales.g, coupling, idealCoupling, inv_inv, max_eq_right h.one_le_r]
  have h1 : 0 ≤ (S.η ^ 2 * S.Q / (4 * Real.pi))⁻¹ := by
    have := Real.pi_pos
    positivity
  refine h.r₀_le.trans ?_
  rw [← Real.log_le_iff_le_exp hr, e]
  linarith

/-- `C exp(2g⁻¹ - cg⁻³) ≤ g`, §11.4. -/
lemma Numbers.covtail (h : Numbers S K) (hK : 4 ≤ K) :
    K * Real.exp (2 * S.g⁻¹ - K⁻¹ * S.g⁻¹ ^ 3) ≤ S.g := by
  have hg := h.g_pos
  have hK0 : 0 < K := by linarith
  set u := S.g⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hg
  have h1 : K ≤ u := by
    rw [hu, le_inv_comm₀ hK0 hg, ← one_div, le_div_iff₀ hK0]
    linarith [h.small]
  have h2 : 4 * u ≤ K⁻¹ * u ^ 3 := by
    rw [inv_mul_eq_div, le_div_iff₀ hK0]
    have : K * 4 ≤ u * u := mul_le_mul h1 (hK.trans h1) (by norm_num) hu0.le
    nlinarith
  have h3 : Real.exp (2 * u - K⁻¹ * u ^ 3) ≤ Real.exp (-(2 * u)) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : u ^ 2 ≤ Real.exp (2 * u) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 2 * u) (by positivity)
    nlinarith
  have h5 : Real.exp (-(2 * u)) ≤ S.g ^ 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← inv_pow]
    exact h4
  calc _ ≤ K * S.g ^ 2 := by gcongr; exact h3.trans h5
    _ = (K * S.g) * S.g := by ring
    _ ≤ 1 * S.g := by gcongr; exact h.small
    _ = S.g := one_mul _

private lemma tail_aux {g P K : ℝ} (hg : 0 < g) (hK : 1 ≤ K)
    (hu1 : 1 ≤ Real.log g⁻¹)
    (h5 : K * (4 * P + K) * Real.log g⁻¹ ^ 1 * g ^ (1 / 20 : ℝ) ≤ 1) :
    K * Real.exp (-(K⁻¹ * g ^ (-(1 / 20) : ℝ))) ≤ g ^ (4 * P) := by
  have h8 : g ^ (4 * P) = Real.exp (-(4 * P * Real.log g⁻¹)) := by
    rw [Real.rpow_def_of_pos hg, Real.log_inv]; congr 1; ring
  have h6 : K * (4 * P + K) * Real.log g⁻¹ ^ 1 ≤ g ^ (-(1 / 20) : ℝ) := by
    rw [Real.rpow_neg hg.le, ← mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hg (1 / 20)).ne'
      (K * (4 * P + K) * Real.log g⁻¹ ^ 1)]
    exact mul_le_of_le_one_left (by positivity) h5
  rw [h8]
  generalize Real.log g⁻¹ = u at *
  generalize g ^ (-(1 / 20) : ℝ) = v at *
  rw [pow_one] at h6
  have hK0 : 0 < K := by linarith
  have h7 : (4 * P + K) * u ≤ K⁻¹ * v := by
    rw [inv_mul_eq_div, le_div_iff₀ hK0]
    linarith
  have h9 : K * Real.exp (-(K * u)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (K * u)
    nlinarith
  calc _ ≤ K * Real.exp (-(4 * P * u) + -(K * u)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK0.le
    _ = Real.exp (-(4 * P * u)) * (K * Real.exp (-(K * u))) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (-(4 * P * u)) * 1 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le
    _ = _ := mul_one _

private lemma mean_aux {g K Cst : ℝ} (hg : 0 < g) (hC : 0 ≤ Cst)
    (h4 : K * √(Cst * 2) * Real.log g⁻¹ ^ 0 * g ^ (3 / 40 : ℝ) ≤ 1) :
    K * √(Cst * (2 * g)) * g ^ (1 / 10 : ℝ) ≤ √g * g ^ (1 / 40 : ℝ) := by
  rw [pow_zero, mul_one] at h4
  have e2 : g ^ (1 / 10 : ℝ) = g ^ (3 / 40 : ℝ) * g ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_add hg]; norm_num
  rw [show Cst * (2 * g) = (Cst * 2) * g by ring, Real.sqrt_mul (by positivity), e2]
  calc _ = (K * √(Cst * 2) * g ^ (3 / 40 : ℝ)) * (√g * g ^ (1 / 40 : ℝ)) := by ring
    _ ≤ 1 * (√g * g ^ (1 / 40 : ℝ)) := by gcongr
    _ = _ := one_mul _

private lemma key_aux {g a x : ℝ} (hg : 0 < g) (h : x * g ^ a ≤ 1) : x ≤ g ^ (-a) := by
  rw [Real.rpow_neg hg.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hg _)]
  exact h

private lemma r₀_ge {S : Scales} {C : ℝ} (hreg : Residual.IsRegular S C (1 / 1000)) :
    1 ≤ S.r₀ := le_trans (by norm_num) hreg.le_r₀

private lemma r₀_le_aux {S : Scales} (hg : 0 < S.g) (hr0 : 0 < S.r) :
    S.r₀ ≤ S.g ^ (1 / 10 : ℝ) * S.r :=
  Nat.floor_le (mul_nonneg (Real.rpow_nonneg hg.le _) hr0.le)

private lemma lengths_aux {S : Scales} {C : ℝ} (hreg : Residual.IsRegular S C (1 / 1000))
    (hP : 10 ≤ S.P) (hr0 : 0 < S.r) :
    2 * S.r₀ ≤ S.r ∧ coupling S.η S.Q S.r₀ ≤ 2 * S.g := by
  have hg := hreg.g_pos
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hexp {a b : ℝ} (h : b ≤ a) : S.g ^ a ≤ S.g ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 h
  have hlen := hreg.lengths S.r₀ (max_le (r₀_ge hreg) ?_) ?_
  · exact ⟨hlen.1, hlen.2.2.1⟩
  · have e : S.r₀ = S.h * S.r := by rw [Scales.h, div_mul_cancel₀ _ hr0.ne']
    rw [e]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hreg.le_h) hr0.le
    have h6 : S.g ^ (S.P / 4) ≤ S.g ^ (1 + 1 / 10 : ℝ) := hexp (by linarith)
    rw [Real.rpow_add hg, Real.rpow_one] at h6
    refine h6.trans ?_
    have h7 : S.g ≤ 1 / 2 := hreg.g_le.trans (by norm_num)
    have h8 := mul_le_mul_of_nonneg_right h7 (Real.rpow_pos_of_pos hg (1 / 10)).le
    linarith
  · exact (r₀_le_aux hg hr0).trans (mul_le_mul_of_nonneg_right (hexp (by norm_num)) hr0.le)

private lemma δ_aux {S : Scales} {C K : ℝ} (hreg : Residual.IsRegular S C (1 / 1000)) (hK : 0 ≤ K)
    (hA : 0 ≤ S.A) (hP : 0 ≤ S.P) (hC : 0 ≤ S.Cst)
    (h2 : K * (S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P) * Real.log S.g⁻¹ ^ 3 *
      S.g ^ (1 / 200 : ℝ) ≤ 1) : K * S.δ ≤ S.g ^ (-(1 / 200) : ℝ) * √S.g := by
  have hd := hreg.δ_le_log (le_trans (by norm_num) hreg.le_log) hA hP hC
  calc K * S.δ ≤ K * (S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P * Real.log S.g⁻¹ ^ 3 * √S.g) :=
        mul_le_mul_of_nonneg_left hd hK
    _ = (K * (S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P) * Real.log S.g⁻¹ ^ 3) * √S.g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (key_aux hreg.g_pos h2) (Real.sqrt_nonneg _)

private lemma N_aux {S : Scales} {C : ℝ} (hreg : Residual.IsRegular S C (1 / 1000))
    (hA : 100 ≤ S.A) (hP : 10 ≤ S.P)
    (h3 : (S.A * S.P + 2) * Real.log S.g⁻¹ ^ 1 * S.g ^ (1 / 100 : ℝ) ≤ 1) :
    4 ≤ S.N ∧ (S.N : ℝ) ≤ S.n := by
  have hlog : 1 ≤ Real.log S.g⁻¹ := le_trans (by norm_num) hreg.le_log
  have hAP : 1000 ≤ S.A * S.P := by
    have := mul_le_mul hA hP (by norm_num) (by linarith)
    linarith
  constructor
  · have : (4 : ℝ) ≤ S.N := by
      refine le_trans ?_ hreg.le_N
      nlinarith
    exact_mod_cast this
  · refine hreg.N_le.trans (le_trans ?_ ((key_aux hreg.g_pos h3).trans (Numbers.n_ge S)))
    rw [pow_one, add_mul]
    linarith

/-- §11.4 under the standing assumptions. -/
lemma standing_numbers (hsp : Residual.SmallPower.Stmt) (hpar : Residual.Params.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) (hK : 1 ≤ K)
    {A : ℝ} (hA : 100 ≤ A) : Standing μ Q A fun S _ => Numbers S K := by
  obtain ⟨Cp, hCp, hpar⟩ := hpar μ Q hμ
  obtain ⟨P0, hpar⟩ := hpar A (1 / 1000) hA (by norm_num)
  refine ⟨max 10 P0, fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP, hP0⟩ := hP
  obtain ⟨L0, e0, hL0, he0, hpar⟩ := hpar Cst P hCst hP0
  have hQ := hμ.nondegenerate
  obtain ⟨e1, he1, h1⟩ := hsp Q 1 K 0 hQ one_pos
  obtain ⟨e2, he2, h2⟩ := hsp Q (1 / 200)
    (K * (A * Cst * (A * P + 2) ^ 2 * √P)) 3 hQ (by norm_num)
  obtain ⟨e3, he3, h3⟩ := hsp Q (1 / 100) (A * P + 2) 1 hQ (by norm_num)
  obtain ⟨e4, he4, h4⟩ := hsp Q (3 / 40) (K * √(Cst * 2)) 0 hQ (by norm_num)
  obtain ⟨e5, he5, h5⟩ := hsp Q (1 / 20) (K * (4 * P + K)) 1 hQ (by norm_num)
  refine ⟨1, min 1 (min e0 (min e1 (min e2 (min e3 (min e4 e5))))), le_rfl, by positivity, ?_⟩
  intro η hη R hR hInd r hr
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨hη1, n0, n1, n2, n3, n4, n5⟩ := hη
  have hr1 : 1 ≤ r :=
    ((Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1 (by norm_num)).trans hR).trans hr.1
  have hreg := hpar η ⟨hη0, n0⟩ R hR hInd r hr
  have hK0 : 0 ≤ K := by linarith
  have hr0 : 0 < r := by linarith
  have h1 := (h1 η ⟨hη0, n1⟩ r).2.2
  have h2 := δ_aux hreg hK0 (by change 0 ≤ A; linarith) (by change 0 ≤ P; linarith)
    (by change 0 ≤ Cst; linarith) (h2 η ⟨hη0, n2⟩ r).2.2
  have h3 := N_aux hreg hA hP (h3 η ⟨hη0, n3⟩ r).2.2
  have h4 := mean_aux hreg.g_pos (by linarith) (h4 η ⟨hη0, n4⟩ r).2.2
  have h5 := tail_aux hreg.g_pos hK (le_trans (by norm_num) hreg.le_log) (h5 η ⟨hη0, n5⟩ r).2.2
  have hlen := lengths_aux hreg hP hr0
  have hr₀ := r₀_le_aux hreg.g_pos hr0
  have hR2 : r ≤ 2 * R := hr.2
  rw [pow_zero, mul_one, Real.rpow_one] at h1
  exact ⟨⟨hη0, hη1⟩, hr1, r₀_ge hreg, hr₀.trans (mul_le_of_le_one_left hr0.le
    (Real.rpow_le_one hreg.g_pos.le (hreg.g_le.trans (by norm_num)) (by norm_num))),
    hreg.g_pos, h1, hP, hCst, hreg.σ_mem, h3.1, h3.2, hreg.δ_pos.le, h2, hreg.le_h, hreg.h_le,
    fun s hs => hInd s ⟨hs.1, by linarith [hs.2, hlen.1]⟩, hlen.2, h4, h5⟩

/-! ### Statements under the standing assumptions -/

lemma standing_and {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} {B B' : Scales → Prop}
    (h : Standing μ Q A fun S _ => B S) (h' : Standing μ Q A fun S _ => B' S) :
    Standing μ Q A fun S _ => B S ∧ B' S := by
  obtain ⟨P1, h⟩ := h
  obtain ⟨P2, h'⟩ := h'
  refine ⟨max P1 P2, fun Cst P hCst hP => ?_⟩
  obtain ⟨L1, e1, hL1, he1, h⟩ := h Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨L2, e2, hL2, he2, h'⟩ := h' Cst P hCst ((le_max_right _ _).trans hP)
  exact ⟨1, min e1 e2, le_rfl, lt_min he1 he2, fun η hη R hR hI r hr =>
    ⟨h η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hI r hr,
      h' η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ R hR hI r hr⟩⟩

lemma standing_mono {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} {B B' : Scales → Prop}
    (hμ : IsDriftLaw μ Q) (h : Standing μ Q A fun S _ => B S)
    (hB : ∀ S : Scales, S.μ = μ → S.Q = Q → IsDriftLaw S.μ S.Q → B S → B' S) :
    Standing μ Q A fun S _ => B' S := by
  obtain ⟨P1, h⟩ := h
  refine ⟨P1, fun Cst P hCst hP => ?_⟩
  obtain ⟨L1, e1, hL1, he1, h⟩ := h Cst P hCst hP
  exact ⟨1, e1, le_rfl, he1, fun η hη R hR hI r hr =>
    hB _ rfl rfl hμ (h η hη R hR hI r hr)⟩

end PlanarDrift.LeadingB
