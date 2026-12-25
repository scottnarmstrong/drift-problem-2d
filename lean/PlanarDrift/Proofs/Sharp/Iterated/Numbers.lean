module

public import PlanarDrift.Statements.Sharp.Iterated
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Excess.Coupling

/-! `Sharp.Numbers`, §13.1: the sizes of the parameters for large powers of two. `Residual.Params`
is used for `ε = 1`; the clauses of `Residual.IsRegular` which contain `ε`, and the three
comparisons with powers of `g`, follow from `g_r → 0` and `g_r^{1/10} r → ∞` as `r = 2ⁿ → ∞`. -/

public section

open MeasureTheory Filter Set Topology Real

namespace PlanarDrift

namespace SharpNumbers

/-- `g_r → 0` as `r → ∞`. -/
lemma tendsto_coupling (η Q : ℝ) :
    Tendsto (coupling η Q) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun r : ℝ => (η ^ 2 * Q / (4 * π))⁻¹ + log r) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_log_atTop
  refine (tendsto_inv_atTop_nhdsGT_zero.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  simp only [Function.comp_apply]
  rw [← coupling_inv hr, inv_inv]

/-- `r₀ → ∞`: `(g^{1/10} r)^{10} = g r^{10} ≥ r⁵ / C`. -/
lemma tendsto_r₀ {S : ℝ → Scales} {C : ℝ} (hC : 0 < C) (hr : ∀ r, (S r).r = r)
    (hreg : ∀ᶠ n : ℕ in atTop, Residual.IsRegular (S (2 ^ n)) C 1) :
    Tendsto (fun n : ℕ => (S (2 ^ n)).r₀) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h5 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ 5 / C) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp
      SharpBasic.tendsto_two_pow).atTop_div_const hC
  filter_upwards [hreg, h5.eventually_ge_atTop ((2 * max M 0) ^ 10)] with n h hn
  set T := S (2 ^ n) with hT
  have er : T.r = 2 ^ n := hr _
  have hr0 : (0 : ℝ) < 2 ^ n := by positivity
  have hg := h.g_pos
  have h1 : 1 ≤ T.g * (C * ((2 : ℝ) ^ n) ^ 5) := by
    have := mul_le_mul_of_nonneg_left h.inv_le hg.le
    rwa [mul_inv_cancel₀ hg.ne', er] at this
  have h2 : (2 * max M 0) ^ 10 ≤ (T.g ^ (1 / 10 : ℝ) * 2 ^ n) ^ 10 := by
    refine hn.trans ?_
    rw [mul_pow, ← rpow_natCast (T.g ^ (1 / 10 : ℝ)), ← rpow_mul hg.le]
    norm_num only
    rw [rpow_one, div_le_iff₀ hC]
    calc ((2 : ℝ) ^ n) ^ 5 = 1 * ((2 : ℝ) ^ n) ^ 5 := (one_mul _).symm
      _ ≤ T.g * (C * ((2 : ℝ) ^ n) ^ 5) * ((2 : ℝ) ^ n) ^ 5 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have h3 : 2 * max M 0 ≤ T.g ^ (1 / 10 : ℝ) * 2 ^ n :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)).1 h2
  have h4 : T.g ^ (1 / 10 : ℝ) / 2 * 2 ^ n ≤ T.r₀ := by
    have := h.le_h
    rwa [Scales.h, er, le_div_iff₀ hr0] at this
  have h6 := le_max_left M 0
  linarith

/-- `δ ≤ K (log g⁻¹)³ g^{1/2}` with `K` which does not depend on the length. -/
lemma delta_le {S : Scales} {C ε : ℝ} (h : Residual.IsRegular S C ε) (hA : 0 ≤ S.A)
    (hCst : 0 ≤ S.Cst) (hl : 1 ≤ log S.g⁻¹) :
    S.δ ≤ S.A * S.Cst * (|S.A * S.P| + 2) ^ 2 * √|S.P| * log S.g⁻¹ ^ 3 * S.g ^ (1 / 2 : ℝ) := by
  have hg := h.g_pos
  have hN : (S.N : ℝ) ≤ (|S.A * S.P| + 2) * log S.g⁻¹ := by
    have h1 : S.A * S.P * log S.g⁻¹ ≤ |S.A * S.P| * log S.g⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h2 : (S.N : ℝ) ≤ S.A * S.P * log S.g⁻¹ + 2 := h.N_le
    linarith only [h1, h2, hl]
  have hs : √(S.P * S.g) ≤ √|S.P| * S.g ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow, ← sqrt_mul (abs_nonneg _)]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_abs_self _) hg.le)
  have hl0 : 0 ≤ log S.g⁻¹ := by linarith
  calc S.δ = S.A * S.Cst * (S.N : ℝ) ^ 2 * √(S.P * S.g) * log S.g⁻¹ := rfl
    _ ≤ S.A * S.Cst * ((|S.A * S.P| + 2) * log S.g⁻¹) ^ 2 * (√|S.P| * S.g ^ (1 / 2 : ℝ)) *
        log S.g⁻¹ := by gcongr
    _ = _ := by ring

end SharpNumbers

open SharpNumbers in
/-- `Sharp.Numbers`, §13.1, from `Residual.Params`. -/
theorem Sharp.Numbers.proof_of (hpar : Residual.Params.Stmt) : Sharp.Numbers.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C, hC, hpar⟩ := hpar μ Q hμ
  refine ⟨C, hC, fun A hA => ?_⟩
  refine SharpFrame.atAll_mono (SharpFrame.atAll_of_standing (hpar A 1 hA one_pos)) ?_
  intro Cst P η hCst hη _ hreg ε K a hε ha
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ with hS
  have hg : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝[>] 0) :=
    (tendsto_coupling η Q).comp SharpBasic.tendsto_two_pow
  set D : ℝ := A * Cst * (|A * P| + 2) ^ 2 * √|P| with hD
  have E : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ ε ∧ ε⁻¹ ≤ log g⁻¹ ∧ 1 ≤ log g⁻¹ ∧
      D / ε * log g⁻¹ ^ 3 * g ^ (1 / 2 : ℝ) ≤ g ^ (0 : ℝ) ∧
      K * log g⁻¹ ^ 0 * g ^ (0 : ℝ) ≤ g ^ (-a) ∧
      |K| * (|A * P| + 2) * log g⁻¹ ^ 1 * g ^ (0 : ℝ) ≤ g ^ (-a) ∧
      |K| * D * log g⁻¹ ^ 3 * g ^ (1 / 2 : ℝ) ≤ g ^ (1 / 2 - a) := by
    filter_upwards [eventually_le hε, eventually_le_log_inv ε⁻¹, eventually_le_log_inv 1,
      eventually_log_pow_mul_rpow_le (D / ε) 3 (show (0 : ℝ) < 1 / 2 by norm_num),
      eventually_log_pow_mul_rpow_le K 0 (show -a < (0 : ℝ) by linarith),
      eventually_log_pow_mul_rpow_le (|K| * (|A * P| + 2)) 1 (show -a < (0 : ℝ) by linarith),
      eventually_log_pow_mul_rpow_le (|K| * D) 3 (show 1 / 2 - a < (1 / 2 : ℝ) by linarith)]
      with g a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  filter_upwards [hreg, hg.eventually E,
    (tendsto_r₀ hC (fun _ => rfl) hreg).eventually_ge_atTop ε⁻¹] with n h e hr₀
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hCst0 : (0 : ℝ) ≤ Cst := by linarith
  have hδ : (S (2 ^ n)).δ ≤ D * log (S (2 ^ n)).g⁻¹ ^ 3 * (S (2 ^ n)).g ^ (1 / 2 : ℝ) :=
    delta_le h hA0 hCst0 e3
  have hg0 := h.g_pos
  refine ⟨{ h with g_le := e1, le_log := e2, le_r₀ := hr₀, δ_le := ?_ }, ?_, ?_, ?_⟩
  · rw [rpow_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hε] at e4
    exact hδ.trans e4
  · simpa only [pow_zero, mul_one, rpow_zero] using e5
  · have hN : ((S (2 ^ n)).N : ℝ) ≤ (|A * P| + 2) * log (S (2 ^ n)).g⁻¹ := by
      have h1 : A * P * log (S (2 ^ n)).g⁻¹ ≤ |A * P| * log (S (2 ^ n)).g⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h2 : ((S (2 ^ n)).N : ℝ) ≤ A * P * log (S (2 ^ n)).g⁻¹ + 2 := h.N_le
      linarith only [h1, h2, e3]
    rw [pow_one, rpow_zero, mul_one, mul_assoc] at e6
    calc K * ((S (2 ^ n)).N : ℝ) ≤ |K| * ((S (2 ^ n)).N : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ |K| * ((|A * P| + 2) * log (S (2 ^ n)).g⁻¹) :=
          mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      _ ≤ _ := e6
  · calc K * (S (2 ^ n)).δ ≤ |K| * (S (2 ^ n)).δ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h.δ_pos.le
      _ ≤ |K| * (D * log (S (2 ^ n)).g⁻¹ ^ 3 * (S (2 ^ n)).g ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
      _ = |K| * D * log (S (2 ^ n)).g⁻¹ ^ 3 * (S (2 ^ n)).g ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := e7

end PlanarDrift
