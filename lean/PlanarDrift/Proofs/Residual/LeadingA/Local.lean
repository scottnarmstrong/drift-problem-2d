module

public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Residual.LocallyGood
public import PlanarDrift.Statements.Residual.Params
public import PlanarDrift.Proofs.Residual.LeadingA.LocalBound

/-! `Residual.Local`, Lemma 11.7, §11.4: the choice of the constants. The probability of the
complement of `𝒢(□_z)` is that of Lemma 11.4 (i), and the moment is that of Proposition 4.9 for the
order
`4`, both at the length `r₀`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace LeadingLocal

lemma one_le_length {η R : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hR : η ^ (-(2 / 5) : ℝ) ≤ R) : 1 ≤ R :=
  (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)).trans hR

/-- The length `r₀` is one of the lengths of §11.4. -/
lemma r₀_mem {S : Scales} {C ε : ℝ} (h : Residual.IsRegular S C ε) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (hP : 80 ≤ S.P) (hr : 0 < S.r) :
    1 ≤ S.r₀ ∧ max 1 (S.g ^ (S.P / 4) * S.r) ≤ S.r₀ ∧ S.r₀ ≤ S.g ^ (1 / 40 : ℝ) * S.r := by
  have hg := h.g_pos
  have hg1 : S.g ≤ 1 / 2 := h.g_le.trans hε
  have e : S.r₀ = S.h * S.r := by rw [Scales.h, div_mul_cancel₀ _ hr.ne']
  have h1 : 1 ≤ S.r₀ := le_trans ((one_le_inv₀ hε0).2 (by linarith)) h.le_r₀
  refine ⟨h1, max_le h1 ?_, ?_⟩
  · rw [e]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h.le_h) hr.le
    calc S.g ^ (S.P / 4) ≤ S.g ^ (1 / 10 + 1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by linarith)
      _ = S.g ^ (1 / 10 : ℝ) * S.g := by rw [Real.rpow_add hg, Real.rpow_one]
      _ ≤ S.g ^ (1 / 10 : ℝ) * (1 / 2) := by gcongr
      _ = _ := by ring
  · rw [e]
    refine mul_le_mul_of_nonneg_right (h.h_le.trans ?_) hr.le
    exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by norm_num)

/-- The condition for `δ` in Lemma 11.4, from `g_{r₀} ≤ 2g`. -/
private lemma delta_cond {C A Cst N P g u : ℝ} (hC : 0 < C) (hA : 2 * C ≤ A) (hCst : 1 ≤ Cst)
    (hP : 0 ≤ P) (hg : 0 < g) (hgu : g ≤ u) (hu : u ≤ 2 * g) (hu1 : u ≤ 1) :
    C * Cst * N ^ 2 * √(P * u) * Real.log u⁻¹ ≤ A * Cst * N ^ 2 * √(P * g) * Real.log g⁻¹ := by
  have hu0 : 0 < u := hg.trans_le hgu
  have h1 : √(P * u) ≤ 2 * √(P * g) := by
    have h0 : 0 ≤ P * g := mul_nonneg hP hg.le
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h0]
    have := mul_le_mul_of_nonneg_left hu hP
    linarith only [this, h0]
  have h2 : Real.log u⁻¹ ≤ Real.log g⁻¹ :=
    Real.log_le_log (by positivity) (inv_anti₀ hg hgu)
  have h3 : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu0).2 hu1)
  calc _ ≤ C * Cst * N ^ 2 * (2 * √(P * g)) * Real.log g⁻¹ := by gcongr
    _ = 2 * C * (Cst * N ^ 2 * √(P * g) * Real.log g⁻¹) := by ring
    _ ≤ A * (Cst * N ^ 2 * √(P * g) * Real.log g⁻¹) := by
        have := h3.trans h2
        gcongr
    _ = _ := by ring

/-- The hypotheses of the bound for one set of data hold under the standing assumptions. -/
theorem exists_localData (hPa : Residual.Params.Stmt) (hGP : Residual.GoodProb.Stmt)
    (hM : Density.Moments.Stmt) {δ₁ C₁ : ℝ} (hC₁ : 0 < C₁) (μ : Measure Drift)
    [IsProbabilityMeasure μ] (Q : ℝ) (hμ : IsDriftLaw μ Q) :
    ∃ Cp B₀ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ δ₁ →
      Standing μ Q A fun S _ => Residual.IsRegular S Cp ε ∧ 80 ≤ S.P ∧ 20 * B₀ ≤ S.P ∧
        ∃ u, LocalData S δ₁ C₁ B₀ u ∧ u ≤ 2 * S.g ∧ u ^ S.P ≤ 2 * S.g ^ S.P := by
  obtain ⟨Cp, -, hPa⟩ := hPa μ Q hμ
  obtain ⟨Cg, hCg, hGP⟩ := hGP
  obtain ⟨P₂, hGP⟩ := hGP μ Q hμ
  obtain ⟨B₀, P₃, hB₀, hM⟩ := hM μ Q hμ 4 (by norm_num)
  refine ⟨Cp, B₀, max 100 (max (2 * C₁) (2 * Cg)), fun A hA ε hε0 hε hεδ => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨P₁, hPa⟩ := hPa A ε hA1 hε0
  refine ⟨max (max 80 (20 * B₀)) (max P₁ (max P₂ P₃)), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨⟨hP80, hPB⟩, hP1, hP2, hP3⟩ := hP
  obtain ⟨L, e1, hL, he1, hPa⟩ := hPa Cst P hCst hP1
  obtain ⟨e2, he2, hGP⟩ := hGP Cst P hCst hP2
  obtain ⟨e3, he3, hM⟩ := hM Cst P hCst hP3
  refine ⟨L, min 1 (min e1 (min e2 e3)), hL, by positivity, ?_⟩
  intro η hη R hR hInd r hr
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨hη1, hη2, hη3, hη4⟩ := hη
  have hR1 := one_le_length hη0 hη1 hR
  have hreg := hPa η ⟨hη0, hη2⟩ R hR hInd r hr
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ with hS
  have hr0 : 0 < S.r := lt_of_lt_of_le (by linarith) hr.1
  obtain ⟨h1, h2, h3⟩ := r₀_mem hreg hε0 hε hP80 hr0
  obtain ⟨l1, l2, l3, l4, -, -, -, l5, -⟩ := hreg.lengths S.r₀ h2 h3
  have hg := hreg.g_pos
  have hu0 : 0 < coupling S.η S.Q S.r₀ := hg.trans_le l2
  have hu1 : coupling S.η S.Q S.r₀ ≤ 1 := by linarith [hreg.g_le]
  have hP0 : 0 ≤ S.P := le_trans (by norm_num) hP80
  have hlog1 : 1 ≤ Real.log S.g⁻¹ :=
    le_trans ((one_le_inv₀ hε0).2 (by linarith)) hreg.le_log
  have hlog : Real.log (coupling S.η S.Q S.r₀)⁻¹ ≤ Real.log S.g⁻¹ :=
    Real.log_le_log (by positivity) (inv_anti₀ hg l2)
  have hPl : 80 ≤ S.P * Real.log S.g⁻¹ :=
    le_trans hP80 (le_mul_of_one_le_right hP0 hlog1)
  have hNA : A * (S.P * Real.log S.g⁻¹) ≤ S.N := by
    have := hreg.le_N
    rwa [mul_assoc] at this
  have hN4 : 4 ≤ S.N := by
    have : (4 : ℝ) ≤ S.N := (by norm_num : (4 : ℝ) ≤ 100 * 80).trans
      ((mul_le_mul hA1 hPl (by norm_num) ((by norm_num : (0 : ℝ) ≤ 100).trans hA1)).trans hNA)
    exact_mod_cast this
  have hrR : S.r₀ ≤ R := by
    have : S.r ≤ 2 * R := hr.2
    linarith
  have hgood := hGP η ⟨hη0, hη3⟩ R hR1 hInd S.r₀ ⟨h1, hrR⟩ S.N S.δ hreg.odd_N (by lia) l5
    (delta_cond hCg hA3 hCst hP0 hg l2 l3 hu1)
  have hmom := hM η ⟨hη0, hη4⟩ R hR1 hInd S.r₀ ⟨h1, by linarith⟩
  refine ⟨hreg, hP80, hPB, _, ?_, l3, l4⟩
  exact
    { eta_pos := hη0
      one_le := h1
      odd_N := hreg.odd_N
      four_le := hN4
      delta_pos := hreg.δ_pos
      delta_le := hreg.δ_le.trans (by linarith)
      delta_small := hreg.δ_le.trans hεδ
      sigma_mem := hreg.σ_mem
      u_eq := rfl
      u_pos := hu0
      u_le := hu1
      P_nonneg := hP0
      B₀_nonneg := hB₀.le
      N_large := by
        refine le_trans ?_ hNA
        have h5 : S.P * Real.log (coupling S.η S.Q S.r₀)⁻¹ ≤ S.P * Real.log S.g⁻¹ := by gcongr
        calc _ ≤ C₁ * (2 * (S.P * Real.log S.g⁻¹)) := by gcongr; linarith
          _ = 2 * C₁ * (S.P * Real.log S.g⁻¹) := by ring
          _ ≤ _ := by gcongr
      bad := fun z => (hgood (S.r₀ • latticePoint z)).1
      moment := fun x => (lintegral_mono fun b => le_add_self).trans (hmom x x) }

/-- The powers of `g` in l.CU.local. -/
lemma power_le {K u g P B₀ : ℝ} (hK : 1 ≤ K) (hu0 : 0 < u) (hu1 : u ≤ 1) (hg : 0 < g)
    (hu : K * u ≤ 1 / 2) (hP : 80 ≤ P) (hB : 20 * B₀ ≤ P) (h : u ^ P ≤ 2 * g ^ P) :
    K * u ^ (9 * P / 40 - B₀ / 4) ≤ g ^ (P / 5) := by
  have h1 : u ^ (P / 5) ≤ 2 * g ^ (P / 5) := by
    have e : ∀ x : ℝ, 0 < x → x ^ (P / 5) = (x ^ P) ^ (1 / 5 : ℝ) := fun x hx => by
      rw [← Real.rpow_mul hx.le]; ring_nf
    rw [e u hu0, e g hg]
    refine (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h2 : u ^ (9 * P / 40 - B₀ / 4) ≤ u ^ (P / 5) * u := by
    rw [← Real.rpow_add_one hu0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have h3 : 0 < g ^ (P / 5) := by positivity
  calc _ ≤ K * (2 * g ^ (P / 5) * u) := by gcongr; exact h2.trans (by gcongr)
    _ = 2 * (K * u) * g ^ (P / 5) := by ring
    _ ≤ 1 * g ^ (P / 5) := by gcongr; linarith
    _ = _ := one_mul _

end LeadingLocal

open LeadingLocal

theorem Residual.Local.proof_of (hC : Model.Continuous.Stmt)
    (hG : Residual.GoodMeasurable.Stmt) (hL : Residual.LocalMean.Stmt)
    (hE : Residual.CompletionExists.Stmt) (hV : Residual.CompletionAverage.Stmt)
    (hU : Residual.Unique.Stmt) (hPa : Residual.Params.Stmt) (hGP : Residual.GoodProb.Stmt)
    (hM : Density.Moments.Stmt) : Residual.Local.Stmt := by
  obtain ⟨δ₁, C₁, K, hδ₁, hC₁, hK, hloc⟩ := exists_local_le hC hG hL hE hV hU
  intro μ _ Q hμ
  obtain ⟨Cp, B₀, A₀, h⟩ := exists_localData hPa hGP hM (δ₁ := δ₁) hC₁ μ Q hμ
  refine ⟨A₀, fun A hA => ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨P₀, h⟩ := h A hA (min (1 / 2) (min δ₁ (1 / (4 * K)))) (by positivity)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨P₀, fun Cst P hCst hP => ?_⟩
  obtain ⟨L, e, hL, he, h⟩ := h Cst P hCst hP
  refine ⟨L, e, hL, he, fun η hη R hR hInd r hr z φ B hφ => ?_⟩
  obtain ⟨hreg, h80, hB, u, hS, hu, huP⟩ := h η hη R hR hInd r hr
  refine (hloc _ B₀ u hS z φ B hφ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hφ.bound 0 (by norm_num) 0)
  refine mul_le_mul_of_nonneg_right (power_le hK hS.u_pos hS.u_le hreg.g_pos ?_ h80 hB huP) hB0
  have h1 := hreg.g_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left hu hK0.le
  linarith only [h1, h2]

end PlanarDrift
