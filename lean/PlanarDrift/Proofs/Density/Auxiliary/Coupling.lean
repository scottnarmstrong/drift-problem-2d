module

public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Proofs.Excess.Coupling

/-! `Density.Coupling.Stmt` (§9.1: comparable couplings) and `Density.CouplingLength.Stmt`
(§9.3: `t g_t^{10}` increases with `t`). Elementary facts on `g_r = (g_1⁻¹ + log r)⁻¹`. -/

public section

open Filter Topology Set Real

namespace PlanarDrift

namespace DensityAux

lemma coupling_one (η Q : ℝ) : coupling η Q 1 = η ^ 2 * Q / (4 * π) := by
  rw [coupling_eq]; simp

/-- `g_s⁻¹ = g_r⁻¹ - log (r / s)`. -/
lemma coupling_inv_sub {η Q s r : ℝ} (hs : 1 ≤ s) (h : s ≤ r) :
    (coupling η Q s)⁻¹ = (coupling η Q r)⁻¹ - log (r / s) := by
  rw [coupling_inv hs, coupling_inv (hs.trans h),
    log_div (ne_of_gt (lt_of_lt_of_le one_pos (hs.trans h)))
      (ne_of_gt (lt_of_lt_of_le one_pos hs))]
  ring

/-- Comparable couplings: the second assertion of `Density.Coupling.Stmt`. -/
lemma comparable (n P : ℝ) (hn : 0 ≤ n) (hP : 0 ≤ P) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ η Q s r : ℝ, 0 < η → 0 < Q →
      coupling η Q 1 ≤ γ → 1 ≤ s → s ≤ r →
      r / s ≤ coupling η Q r ^ (-n) ∨ r / s ≤ coupling η Q s ^ (-n) →
      coupling η Q r ≤ coupling η Q s ∧ coupling η Q s ≤ 2 * coupling η Q r ∧
        coupling η Q s ^ P ≤ 2 * coupling η Q r ^ P := by
  -- the factor `κ` with `κ ≤ 2` and `κ ^ P ≤ 2`
  set κ : ℝ := 2 ^ (P + 1)⁻¹ with hκ
  have hP1 : 0 < P + 1 := by linarith
  have hκ1 : 1 < κ := one_lt_rpow one_lt_two (inv_pos.2 hP1)
  have hκ0 : 0 < κ := one_pos.trans hκ1
  have hκ2 : κ ≤ 2 := by
    calc κ ≤ 2 ^ (1 : ℝ) := by
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = 2 := rpow_one _
  have hκP : κ ^ P ≤ 2 := by
    rw [hκ, ← rpow_mul zero_le_two]
    calc (2 : ℝ) ^ ((P + 1)⁻¹ * P) ≤ 2 ^ (1 : ℝ) := by
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [inv_mul_le_iff₀ hP1]; linarith
      _ = 2 := rpow_one _
  set ε : ℝ := 1 - κ⁻¹ with hε
  have hε0 : 0 < ε := sub_pos.2 (inv_lt_one_of_one_lt₀ hκ1)
  have hev : ∀ᶠ x : ℝ in atTop, n * log x ≤ ε * x ∧ 1 ≤ x := by
    have h := Real.isLittleO_log_id_atTop.bound (c := ε / (n + 1)) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx h1
    refine ⟨?_, h1⟩
    rw [norm_of_nonneg (log_nonneg h1), id, norm_of_nonneg (by linarith)] at hx
    calc n * log x ≤ (n + 1) * log x := by
          have := log_nonneg h1; nlinarith
      _ ≤ (n + 1) * (ε / (n + 1) * x) := by gcongr
      _ = ε * x := by field_simp
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  have hX1 : 1 ≤ X := (hX X le_rfl).2
  have hX0 : 0 < X := one_pos.trans_le hX1
  refine ⟨X⁻¹, inv_pos.2 hX0, fun η Q s r hη hQ hγ hs hsr h => ?_⟩
  have hr : 1 ≤ r := hs.trans hsr
  have hgr := coupling_pos hη hQ r
  have hgs := coupling_pos hη hQ s
  have hanti := coupling_anti hη hQ hsr
  have h1 : coupling η Q 1 = η ^ 2 * Q / (4 * π) := coupling_one η Q
  have hrγ : coupling η Q r ≤ X⁻¹ := by
    refine (coupling_le_g0 hη hQ r).trans ?_
    rwa [← h1]
  have hlog : r / s ≤ coupling η Q r ^ (-n) := by
    rcases h with h | h
    · exact h
    · exact h.trans (rpow_le_rpow_of_nonpos hgr hanti (neg_nonpos.2 hn))
  set x : ℝ := (coupling η Q r)⁻¹ with hx
  have hXx : X ≤ x := by
    rw [hx]; exact (le_inv_comm₀ hX0 hgr).2 hrγ
  have hx0 : 0 < x := hX0.trans_le hXx
  have hrs : 0 < r / s := div_pos (one_pos.trans_le hr) (one_pos.trans_le hs)
  have h2 : log (r / s) ≤ n * log x := by
    refine (log_le_log hrs hlog).trans_eq ?_
    rw [log_rpow hgr, hx, log_inv]; ring
  have h3 : κ⁻¹ * x ≤ (coupling η Q s)⁻¹ := by
    rw [coupling_inv_sub hs hsr, ← hx]
    have := (hX x hXx).1
    have h4 : ε * x = x - κ⁻¹ * x := by rw [hε]; ring
    linarith
  have h4 : coupling η Q s ≤ κ * coupling η Q r := by
    have h5 := inv_anti₀ (mul_pos (inv_pos.2 hκ0) hx0) h3
    rwa [inv_inv, mul_inv, inv_inv, hx, inv_inv] at h5
  refine ⟨hanti, h4.trans (by gcongr), ?_⟩
  calc coupling η Q s ^ P ≤ (κ * coupling η Q r) ^ P := rpow_le_rpow hgs.le h4 hP
    _ = κ ^ P * coupling η Q r ^ P := mul_rpow hκ0.le hgr.le
    _ ≤ 2 * coupling η Q r ^ P := by gcongr

end DensityAux

open DensityAux

theorem Density.Coupling.proof : Density.Coupling.Stmt := by
  refine ⟨fun η Q hη hQ => ⟨coupling_one η Q, fun r => ?_, fun s r h => coupling_anti hη hQ h,
    fun s r hs h => coupling_inv_sub hs h, fun h1 r hr => ?_⟩, comparable, fun Q γ hQ hγ => ?_⟩
  · exact ⟨coupling_pos hη hQ r, (coupling_le_g0 hη hQ r).trans_eq (coupling_one η Q).symm⟩
  · rw [coupling_inv hr, ← coupling_one η Q]
    have : 1 ≤ (coupling η Q 1)⁻¹ := (one_le_inv₀ (coupling_pos hη hQ 1)).2 h1
    linarith
  · obtain ⟨η₀, h0, h⟩ := exists_eta_of_eventually (eventually_le hγ) hQ
    exact ⟨η₀, h0, fun η hη => h η hη 1⟩

theorem Density.CouplingLength.proof : Density.CouplingLength.Stmt := by
  intro η Q hη hQ h1 a ha b _ hab
  have ha1 : (1 : ℝ) ≤ a := ha
  have ha0 : 0 < a := one_pos.trans_le ha1
  have hb0 : 0 < b := ha0.trans_le hab
  have hga := coupling_pos hη hQ a
  have hgb := coupling_pos hη hQ b
  have hg10 : coupling η Q a ≤ 1 / 10 :=
    (coupling_le_g0 hη hQ a).trans (by rwa [← coupling_one η Q])
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (coupling η Q a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (coupling η Q b)⁻¹ := ⟨_, rfl⟩
  have hx10 : 10 ≤ x := by
    rw [hx]; exact (le_inv_comm₀ (by norm_num) hga).2 (by simpa [one_div] using hg10)
  have hx0 : 0 < x := by linarith
  have hxy : y - x = log (b / a) := by
    have := coupling_inv_sub (η := η) (Q := Q) ha1 hab
    rw [← hx, ← hy] at this
    linarith
  have hd : 0 ≤ y - x := by
    rw [hxy]; exact log_nonneg ((one_le_div ha0).2 hab)
  have hy0 : 0 < y := by linarith
  have key : (y / x) ^ (10 : ℕ) ≤ b / a := by
    have h2 : y / x ≤ exp ((y - x) / 10) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [div_le_iff₀ hx0]
      nlinarith
    calc (y / x) ^ (10 : ℕ) ≤ exp ((y - x) / 10) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = exp (y - x) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ = b / a := by rw [hxy, exp_log (div_pos hb0 ha0)]
  have ea : coupling η Q a = x⁻¹ := by rw [hx, inv_inv]
  have eb : coupling η Q b = y⁻¹ := by rw [hy, inv_inv]
  rw [div_pow, div_le_div_iff₀ (by positivity) ha0] at key
  have h3 : a / x ^ (10 : ℕ) ≤ b / y ^ (10 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc a * coupling η Q a ^ (10 : ℕ) = a / x ^ (10 : ℕ) := by rw [ea, inv_pow, div_eq_mul_inv]
    _ ≤ b / y ^ (10 : ℕ) := h3
    _ = b * coupling η Q b ^ (10 : ℕ) := by rw [eb, inv_pow, div_eq_mul_inv]

end PlanarDrift
