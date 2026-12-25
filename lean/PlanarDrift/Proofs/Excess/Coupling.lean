module

public import PlanarDrift.Defs.Running
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Elementary facts on the numbers `g_r = coupling η Q r`, and the rule "take `η` small": every
property which holds for all small `g > 0` holds for `g_r`, for every `r`, if `η` is small. In the
assemblies of Section 12 this replaces every inequality between powers of `g_r`. -/

public section

open Filter Topology Set Real

namespace PlanarDrift

/-- `g₀ = η²Q/(4π)`. -/
lemma g0_pos {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) : 0 < η ^ 2 * Q / (4 * π) := by positivity

lemma coupling_eq (η Q r : ℝ) :
    coupling η Q r = ((η ^ 2 * Q / (4 * π))⁻¹ + log (max 1 r))⁻¹ := rfl

lemma coupling_pos {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) (r : ℝ) : 0 < coupling η Q r := by
  have h := inv_pos.2 (g0_pos hη hQ)
  have h2 : 0 ≤ log (max 1 r) := log_nonneg (le_max_left _ _)
  rw [coupling_eq]
  positivity

lemma coupling_le_g0 {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) (r : ℝ) :
    coupling η Q r ≤ η ^ 2 * Q / (4 * π) := by
  have h2 : 0 ≤ log (max 1 r) := log_nonneg (le_max_left _ _)
  rw [coupling_eq]
  calc _ ≤ ((η ^ 2 * Q / (4 * π))⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.2 (g0_pos hη hQ)) (by linarith)
    _ = _ := inv_inv _

lemma coupling_anti {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) {r s : ℝ} (h : r ≤ s) :
    coupling η Q s ≤ coupling η Q r := by
  have h1 := inv_pos.2 (g0_pos hη hQ)
  have h2 : 0 ≤ log (max 1 r) := log_nonneg (le_max_left _ _)
  rw [coupling_eq, coupling_eq]
  refine inv_anti₀ (by positivity) ?_
  gcongr

lemma coupling_inv {η Q r : ℝ} (hr : 1 ≤ r) :
    (coupling η Q r)⁻¹ = (η ^ 2 * Q / (4 * π))⁻¹ + log r := by
  rw [coupling_eq, inv_inv, max_eq_right hr]

/-- `g_r log r ≤ 1`. -/
lemma coupling_mul_log_le {η Q r : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hr : 1 ≤ r) :
    coupling η Q r * log r ≤ 1 := by
  have h := coupling_pos hη hQ r
  have h1 := inv_pos.2 (g0_pos hη hQ)
  have h2 := coupling_inv (η := η) (Q := Q) hr
  rw [← mul_inv_cancel₀ h.ne']
  gcongr
  linarith

/-- "`η` is small": a property of all small `g > 0` holds for every `g_r`. -/
theorem exists_eta_of_eventually {p : ℝ → Prop} (h : ∀ᶠ g in 𝓝[>] (0 : ℝ), p g) {Q : ℝ}
    (hQ : 0 < Q) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ r, p (coupling η Q r) := by
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hδ : 0 < δ := hδ
  set a := δ * (4 * π) / (Q * 2) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨√a, by positivity, fun η hη r => h ⟨coupling_pos hη.1 hQ r, ?_⟩⟩
  refine (coupling_le_g0 hη.1 hQ r).trans_lt ?_
  have h2 : η ^ 2 ≤ a := by
    calc η ^ 2 ≤ √a ^ 2 := pow_le_pow_left₀ hη.1.le hη.2 2
      _ = a := Real.sq_sqrt ha0.le
  calc η ^ 2 * Q / (4 * π) ≤ a * Q / (4 * π) := by gcongr
    _ = δ / 2 := by rw [ha]; field_simp
    _ < δ := by linarith

/-! ### Small powers -/

lemma eventually_pos : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin

lemma eventually_le {a : ℝ} (ha : 0 < a) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ a :=
  nhdsWithin_le_nhds (Iic_mem_nhds ha)

/-- `C g^a → 0` for `a > 0`. -/
lemma eventually_const_mul_rpow_le (C : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), C * g ^ a ≤ ε := by
  have h : Tendsto (fun g : ℝ => C * g ^ a) (𝓝[>] 0) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hε)

/-- `C g^a ≤ g^b` for `b < a`. -/
lemma eventually_const_mul_rpow_le_rpow (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), C * g ^ a ≤ g ^ b := by
  filter_upwards [eventually_const_mul_rpow_le C (sub_pos.2 hab) one_pos,
    eventually_pos] with g h hg
  calc C * g ^ a = C * g ^ (a - b) * g ^ b := by
        rw [mul_assoc, ← Real.rpow_add hg]; congr 2; ring
    _ ≤ 1 * g ^ b := by gcongr
    _ = _ := one_mul _

/-- `log g⁻¹ → ∞`. -/
lemma eventually_le_log_inv (C : ℝ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), C ≤ log g⁻¹ :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop C

/-- `C (log g⁻¹)^k g^a ≤ g^b` for `b < a`. -/
lemma eventually_log_pow_mul_rpow_le (C : ℝ) (k : ℕ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), C * log g⁻¹ ^ k * g ^ a ≤ g ^ b := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.2 hab)).bound
    (c := (|C| + 1)⁻¹) (by positivity)
  have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually h1
  filter_upwards [h2, eventually_pos, eventually_le_log_inv 0] with g h hg hl
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.inv_rpow hg.le, ← Real.rpow_neg hg.le, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  have h3 : C * log g⁻¹ ^ k ≤ g ^ (-(a - b)) := by
    calc C * log g⁻¹ ^ k ≤ (|C| + 1) * log g⁻¹ ^ k := by
          gcongr; linarith [le_abs_self C]
      _ = log g⁻¹ ^ k * (|C| + 1) := mul_comm _ _
      _ ≤ _ := h
  calc C * log g⁻¹ ^ k * g ^ a ≤ g ^ (-(a - b)) * g ^ a := by gcongr
    _ = _ := by rw [← Real.rpow_add hg]; congr 1; ring

end PlanarDrift
