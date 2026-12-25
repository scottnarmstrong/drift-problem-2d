module

public import PlanarDrift.Proofs.Sharp.Test.SplitIdentity
public import PlanarDrift.Proofs.Bg.FracNorms.Duality
public import PlanarDrift.Proofs.Elliptic.Interior.Cutoff
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Sharp.Test.Split` ((13.3), §13.1), second part: the norms of a test function and of
its gradient, the pairing in a square, and the estimate linear in `d`, which is enough if `d` is
bounded below. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Split

variable {V : Set Plane} {L₀ L σ d : ℝ} {ρ k : Plane → ℝ} {e : Plane → Plane}
  {u w : Plane → ℝ} {p q : Plane → Plane} {z : Plane} {l : ℝ}

/-- The norm of order `1/10` of a function of class `C¹` with compact support, in all squares of
bounded side. -/
lemma exists_posNorm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : Plane → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Plane) (l : ℝ), 0 < l → l ≤ R →
      posNorm (1 / 10) z l F ≤ ENNReal.ofReal K := by
  obtain ⟨M, hM⟩ := hF.continuous.bounded_above_of_compact_support hc
  obtain ⟨Λ, hΛ⟩ := hF.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨C, hC, h⟩ := TK.PosOfDecay.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num)
    (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨C * (M + 2 * Λ * |R| + 1), by positivity, fun z l hl hR => ?_⟩
  refine (h E z l hl F).2.trans ?_
  rw [ENNReal.ofReal_mul hC.le]
  gcongr
  refine (InteriorAux.holderNorm_le_of_lipschitz hl Λ.2 hM fun x y => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · simpa [dist_eq_norm] using hΛ.dist_le_mul x y
  · have : (Λ : ℝ) * l ≤ Λ * |R| := by gcongr; exact hR.trans (le_abs_self R)
    change M + 2 * (Λ : ℝ) * l ≤ _
    linarith

/-- The norms of a test function and of its gradient. -/
lemma exists_test_norms {ψ : Plane → ℝ} (hψ : IsTest V ψ) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Plane) (l : ℝ), 0 < l → l ≤ R →
      posNorm (1 / 10) z l ψ ≤ ENNReal.ofReal K ∧
      posNorm (1 / 10) z l (∇ ψ) ≤ ENNReal.ofReal K := by
  have h1 : ContDiff ℝ 1 (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp
      (hψ.contDiff.fderiv_right (m := 1) (by norm_cast))
  obtain ⟨K, hK, a⟩ := exists_posNorm_le (hψ.contDiff.of_le (by norm_cast)) hψ.compact R
  obtain ⟨K', hK', a'⟩ := exists_posNorm_le h1 hψ.hasCompactSupport_gradient R
  exact ⟨max K K', lt_max_of_lt_left hK, fun z l hl hR =>
    ⟨(a z l hl hR).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      (a' z l hl hR).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩⟩

/-- The pairing of the norms of order `-1/10` and `1/10`, for the integral over a square. -/
lemma abs_setIntegral_le (hl : 0 < l) {G Ψ : Plane → Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : negNorm (1 / 10) z l G ≤ ENNReal.ofReal a)
    (h2 : posNorm (1 / 10) z l Ψ ≤ ENNReal.ofReal b) :
    |∫ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ l ^ 2 * (a * b) := by
  have h := (FracNorms.pairing_abs_le hl (1 / 10) (G := G)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)).trans (mul_le_mul' h1 h2)
  rw [← ENNReal.ofReal_mul ha, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [Hoelder.setIntegral_eq_sq_mul hl, abs_mul, abs_of_pos (by positivity : 0 < l ^ 2)]
  gcongr

/-- Cauchy–Schwarz. -/
lemma abs_integral_mul_le {μ : Measure Plane} {f g : Plane → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ENNReal.ofReal |∫ x, f x * g x ∂μ| ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf.aestronglyMeasurable
    hg.aestronglyMeasurable
  rwa [eLpNorm_one_eq_lintegral_enorm
    (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)] at h

lemma norm_unitX : ‖unitX‖ = 1 := by simp [unitX]

/-- The estimate linear in `d`: each of the three terms is of this order. -/
theorem exists_rough (hA : Sharp.Test.AffineSolution.Stmt) (L₀ : ℝ) {ψ : Plane → ℝ}
    (hψ : IsTest V ψ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L σ d : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (u w : Plane → ℝ)
        (p q : Plane → Plane), Setting V L₀ L σ d ρ k e u w p q →
        |defectOf V L σ ρ k e u q ψ| ≤ C * d := by
  obtain ⟨A, hA0, hA⟩ := hA
  obtain ⟨K, hK, hN⟩ := exists_test_norms hψ (3 * L₀)
  have hΔ := memLp_laplacian hψ
  refine ⟨2 * (eLpNorm (Δ ψ) 2 volume).toReal + (∫ x, |ψ x|) + 9 * L₀ ^ 2 * (A * K), ?_, ?_⟩
  · have : 0 ≤ ∫ x, |ψ x| := integral_nonneg fun x => abs_nonneg _
    positivity
  intro L σ d ρ k e u w p q h
  have hL := h.side_pos
  have hd := h.d_mem.1
  have hx := isH1_coord h.isOpen h.subset
  have t1 : |σ * ∫ x in V, (u x - x 0) * Δ ψ x| ≤
      2 * ((eLpNorm (Δ ψ) 2 volume).toReal * d) := by
    have h1 := (abs_integral_mul_le (h.isH1.memLp.sub hx.memLp) (hΔ.restrict V)).trans
      (mul_le_mul' h.close (eLpNorm_mono_measure _ Measure.restrict_le_self))
    rw [← ENNReal.ofReal_toReal hΔ.eLpNorm_ne_top, ← ENNReal.ofReal_mul hd,
      ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm d] at h1
    rw [abs_mul, abs_of_pos (by linarith [h.σ_mem.1])]
    exact mul_le_mul h.σ_mem.2 h1 (abs_nonneg _) (by norm_num)
  have t2 : |∫ x, ψ x * ⟪e x, unitX⟫| ≤ (∫ x, |ψ x|) * d := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (f := fun x => ψ x * ⟪e x, unitX⟫)
      ((hψ.continuous.integrable_of_hasCompactSupport hψ.compact).abs.mul_const d)
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ V
    · rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (abs_nonneg _)
      rw [norm_unitX, mul_one]
      exact h.norm_le (h.subset' hx)
    · simp [hψ.eq_zero_of_notMem hx]
  have t3 : |∫ x in openSquare 0 L, ⟪∇ ψ x, flux ρ k q x - σ • q x⟫| ≤
      9 * L₀ ^ 2 * (A * K) * d := by
    obtain ⟨-, -, -, -, -, a⟩ := hA 0 L σ d ρ k hL h.isCoeff h.σ_mem h.d_mem h.excess_le w q
      h.isH1' h.sol' h.isH10
    have h1 := abs_setIntegral_le hL (by positivity) hK.le a (hN 0 L hL h.side.2).2
    simp only [real_inner_comm (∇ ψ _)] at h1
    refine h1.trans ?_
    calc L ^ 2 * (A * d * K) ≤ (3 * L₀) ^ 2 * (A * d * K) := by gcongr; exact h.side.2
      _ = _ := by ring
  rw [defectOf]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  exact le_of_eq (by ring)

end PlanarDrift.Split
