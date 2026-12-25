module

public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Good.Squares
public import PlanarDrift.Proofs.Excess.Coupling

/-! `Density.GoodScale.Stmt`, (9.1), §9.1, from `Good.Probability` (Lemma 8.3),
which already contains `ā_r ∈ [1/2, 2]`. With `δ` as there and `S ≤ M g^{-a} r`, `g = g_r`, one has
`δ ≤ C' g^{1/2 - 9a/8} log g⁻¹ ≤ g^κ` for small `η`. The second assertion is the definition of a
good square. -/

public section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

namespace PlanarDrift

namespace DensityAux

/-- A `δ`-good square is `δ'`-good for `δ ≤ δ' ≤ 1`. -/
lemma isGoodSquare_mono (η σ r δ δ' : ℝ) (b : Drift) (x : Plane) (S : ℝ) (h : δ ≤ δ')
    (h1 : δ' ≤ 1) (hg : IsGoodSquare η σ r δ b x S) : IsGoodSquare η σ r δ' b x S :=
  ⟨hg.eta_pos, hg.length_pos, hg.length_le, hg.sigma_mem, ⟨hg.delta_mem.1.trans_le h, h1⟩,
    ⟨hg.good.residual.trans (ENNReal.ofReal_le_ofReal h), fun z hz =>
      (hg.good.excess z hz).trans (ENNReal.ofReal_le_ofReal h)⟩⟩

end DensityAux

open DensityAux

theorem Density.GoodScale.proof_of (hP : Good.Probability.Stmt) : Density.GoodScale.Stmt := by
  obtain ⟨C, hC0, h⟩ := hP
  refine ⟨⟨C, fun μ _ Q hlaw => ?_⟩, isGoodSquare_mono⟩
  obtain ⟨P₀, h⟩ := h μ Q hlaw
  refine ⟨P₀, fun a κ M _ hκ hM hak => ?_⟩
  intro Cst P hCst hPP
  obtain ⟨η₀, hη₀, h⟩ := h Cst P hCst hPP
  have hab : κ < 1 / 2 - 9 / 8 * a := by linarith
  obtain ⟨η₁, hη₁, hsmall⟩ := exists_eta_of_eventually
    ((eventually_log_pow_mul_rpow_le (C * Cst * M ^ (9 / 8 : ℝ) * √P) 1 hab).and
      (eventually_le one_pos)) hlaw.nondegenerate
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun η hη R hR hI r hr S hrS hS x => ?_⟩
  have hη0 : η ∈ Ioc 0 η₀ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨hsm, hg1⟩ := hsmall η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ r
  have hg := coupling_pos hη.1 hlaw.nondegenerate r
  set g := coupling η Q r with hgdef
  have hr0 : 0 < r := one_pos.trans_le hr.1
  have hM0 : 0 < M := one_pos.trans_le hM
  have hratio1 : 1 ≤ S / r := (one_le_div hr0).2 hrS
  have hratio0 : 0 ≤ S / r := zero_le_one.trans hratio1
  have hratio : S / r ≤ M * g ^ (-a) := by
    rw [div_le_iff₀ hr0]; exact hS
  have hlog : 0 ≤ log g⁻¹ := log_nonneg (one_le_inv_iff₀.2 ⟨hg, hg1⟩)
  set δ := C * Cst * (S / r) ^ (9 / 8 : ℝ) * √(P * g) * log g⁻¹ with hδ
  have hCst0 : 0 ≤ Cst := zero_le_one.trans hCst
  have hδle : δ ≤ g ^ κ := by
    have h1 : (S / r) ^ (9 / 8 : ℝ) ≤ M ^ (9 / 8 : ℝ) * g ^ (-(9 / 8 * a)) := by
      refine (rpow_le_rpow hratio0 hratio (by norm_num)).trans_eq ?_
      rw [mul_rpow hM0.le (rpow_nonneg hg.le _), ← rpow_mul hg.le]
      congr 2
      ring
    have h2 : √(P * g) = √P * g ^ (1 / 2 : ℝ) := by
      rw [sqrt_mul' _ hg.le, sqrt_eq_rpow g]
    have h3 : g ^ (1 / 2 - 9 / 8 * a) = g ^ (-(9 / 8 * a)) * g ^ (1 / 2 : ℝ) := by
      rw [← rpow_add hg]; congr 1; ring
    calc δ ≤ C * Cst * (M ^ (9 / 8 : ℝ) * g ^ (-(9 / 8 * a))) * √(P * g) * log g⁻¹ := by
          rw [hδ]; gcongr
      _ = C * Cst * M ^ (9 / 8 : ℝ) * √P * log g⁻¹ ^ 1 * g ^ (1 / 2 - 9 / 8 * a) := by
          rw [h2, h3]; ring
      _ ≤ g ^ κ := hsm
  have hδ1 : g ^ κ ≤ 1 := rpow_le_one hg.le hg1 hκ.le
  have hsub : {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η r) r (g ^ κ) b x S} ⊆
      {b : Drift | ¬IsGoodSquare η (runningDiffusivity μ η r) r δ b x S} :=
    fun b hb hgood => hb (isGoodSquare_mono _ _ _ _ _ _ _ _ hδle hδ1 hgood)
  refine (measure_mono hsub).trans ((h η hη0 R hR hI r S δ x hr hrS hδ
    (hδle.trans hδ1)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← hgdef]
  have h4 : (S / r) ^ 2 ≤ M ^ 2 * g ^ (-(2 * a)) := by
    refine (pow_le_pow_left₀ hratio0 hratio 2).trans_eq ?_
    rw [mul_pow, ← rpow_mul_natCast hg.le]
    congr 2
    push_cast; ring
  have h5 : g ^ (P - 2 * a) = g ^ (-(2 * a)) * g ^ P := by
    rw [← rpow_add hg]; congr 1; ring
  calc C * (S / r) ^ 2 * g ^ P ≤ C * (M ^ 2 * g ^ (-(2 * a))) * g ^ P := by gcongr
    _ = C * M ^ 2 * g ^ (P - 2 * a) := by rw [h5]; ring

end PlanarDrift
