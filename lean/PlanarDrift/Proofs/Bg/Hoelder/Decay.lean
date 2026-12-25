module

public import PlanarDrift.Defs.Coarse
import PlanarDrift.Proofs.Bg.Hoelder.Caccioppoli
import PlanarDrift.Proofs.Bg.Hoelder.Cut
import PlanarDrift.Proofs.Bg.Hoelder.Ring
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Hole filling for solutions of `-∇·(𝐚∇u) = ∇·g + q` and the decay of the energy in small squares.
Tool for `Bg.InteriorHolder` (§6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Hoelder

/-- A cutoff function, and Caccioppoli's inequality with `q` in `L²`. -/
theorem exists_caccioppoli_square {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (L : ℝ) (ρ k u q : Plane → ℝ) (p g : Plane → Plane), 0 < L →
      IsCoeff (openSquare y L) ρ k → (∀ᵐ x ∂volume.restrict (openSquare y L),
        lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) → IsH1 (openSquare y L) u p →
      MemLp g 2 (volume.restrict (openSquare y L)) →
      MemLp q 2 (volume.restrict (openSquare y L)) → IsWeakSol (openSquare y L) ρ k g q p →
      ∀ (ζ : Plane → ℝ), IsTest (openSquare y L) ζ → (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) → ∀ c : ℝ,
      ∫ x in openSquare y L, ζ x ^ 2 * ‖p x‖ ^ 2 ≤
        C * ((∫ x in openSquare y L, (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2) +
          (∫ x in openSquare y L, ‖g x‖ ^ 2) + L ^ 2 * ∫ x in openSquare y L, q x ^ 2) := by
  obtain ⟨CP, hCP, hP⟩ := Bg.Poincare.proof
  set m := lam⁻¹ with hm
  have hm1 : 1 ≤ m := (one_le_inv₀ hlam).2 hlam1
  have hm0 : 0 < m := by linarith
  refine ⟨68 * m ^ 4 + 4 + 8 * m ^ 2 + 8 * CP * m ^ 2, by positivity, ?_⟩
  intro y L ρ k u q p g hL hc hb hu hg hq h ζ hζ h01 c
  set V := openSquare y L with hVdef
  have hV : IsOpen V := Spaces.isOpen_openSquare y L
  have : IsFiniteMeasure (volume.restrict V) := Spaces.isFiniteMeasure_openSquare _ _
  have h1 := caccioppoli hlam hlam1 hV hc hb hu hg hq h hζ h01 c
  have hw := isH10_test hV hu hζ c
  have h2 := (hP y L hL _ _).1 V hV subset_rfl hw
  set X := ∫ x in V, ζ x ^ 2 * ‖p x‖ ^ 2 with hX
  set Y := ∫ x in V, (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2 with hY
  set G := ∫ x in V, ‖g x‖ ^ 2 with hG
  set S := ∫ x in V, q x ^ 2 with hS
  have hG0 : 0 ≤ G := integral_nonneg fun x => by positivity
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun x => by positivity
  have hX0 : 0 ≤ X := integral_nonneg fun x => by positivity
  have mp := memLp_cut_smul hu hζ h01
  have mY := memLp_smul_grad hu hζ c
  have iX : Integrable (fun x => ζ x ^ 2 * ‖p x‖ ^ 2) (volume.restrict V) := by
    refine mp.norm.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have iY : Integrable (fun x => (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2) (volume.restrict V) := by
    refine mY.norm.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- the gradient of the test function
  have h3 : ∫ x in V, ‖ζ x ^ 2 • p x + (2 * ζ x * (u x - c)) • ∇ ζ x‖ ^ 2 ≤ 2 * X + 8 * Y := by
    rw [hX, hY, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iX.const_mul _) (iY.const_mul _)]
    refine integral_mono hw.gradMemLp.norm.integrable_sq
      ((iX.const_mul _).add (iY.const_mul _)) fun x => ?_
    obtain ⟨a, b⟩ := h01 x
    have b1 : ‖ζ x ^ 2 • p x‖ ≤ ζ x * ‖p x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
      calc _ ≤ ζ x * 1 * ‖p x‖ := by gcongr
        _ = _ := by ring
    have b2 : ‖(2 * ζ x * (u x - c)) • ∇ ζ x‖ ≤ 2 * (|u x - c| * ‖∇ ζ x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ 2 * 1 * |u x - c| * ‖∇ ζ x‖ := by gcongr
        _ = _ := by ring
    have b3 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add b1 b2)) 2
    refine b3.trans ?_
    rw [← sq_abs (u x - c)]
    nlinarith [sq_nonneg (ζ x * ‖p x‖ - 2 * (|u x - c| * ‖∇ ζ x‖))]
  -- the source
  have h4 : 2 * m * ∫ x in V, q x * (ζ x ^ 2 * (u x - c)) ≤
      4 * CP * L ^ 2 * m ^ 2 * S + (4 * CP * L ^ 2)⁻¹ * ∫ x in V, (ζ x ^ 2 * (u x - c)) ^ 2 := by
    rw [hS, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hq.integrable_sq.const_mul _) (hw.memLp.integrable_sq.const_mul _)]
    refine integral_mono ((hq.integrable_mul hw.memLp).const_mul _)
      ((hq.integrable_sq.const_mul _).add (hw.memLp.integrable_sq.const_mul _)) fun x => ?_
    simp only
    set t := ζ x ^ 2 * (u x - c)
    have : 4 * CP * L ^ 2 * m ^ 2 * q x ^ 2 + (4 * CP * L ^ 2)⁻¹ * t ^ 2 - 2 * m * (q x * t) =
        (4 * CP * L ^ 2)⁻¹ * (4 * CP * L ^ 2 * m * q x - t) ^ 2 := by
      field_simp; ring
    have h0 : 0 ≤ (4 * CP * L ^ 2)⁻¹ * (4 * CP * L ^ 2 * m * q x - t) ^ 2 := by positivity
    linarith
  have h5 : (4 * CP * L ^ 2)⁻¹ * ∫ x in V, (ζ x ^ 2 * (u x - c)) ^ 2 ≤ (2 * X + 8 * Y) / 4 := by
    calc _ ≤ (4 * CP * L ^ 2)⁻¹ * (CP * L ^ 2 * (2 * X + 8 * Y)) := by
          have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          gcongr
      _ = _ := by field_simp
  have h6 : X ≤ 2 * ((34 * m ^ 4 + 2) * Y + 4 * m ^ 2 * G + 4 * CP * L ^ 2 * m ^ 2 * S) := by
    linarith
  refine h6.trans ?_
  have t1 : 0 ≤ (8 * m ^ 2 + 8 * CP * m ^ 2) * Y := by positivity
  have t2 : 0 ≤ (68 * m ^ 4 + 4 + 8 * CP * m ^ 2) * G := by positivity
  have t3 : 0 ≤ (68 * m ^ 4 + 4 + 8 * m ^ 2) * (L ^ 2 * S) := by positivity
  linarith

/-- Hole filling: the energy in a square is at most a part of that in the square of three times the
side. -/
theorem exists_hole_filling {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < K ∧
      ∀ (y : Plane) (s : ℝ) (ρ k u q : Plane → ℝ) (p g : Plane → Plane), 0 < s →
      IsCoeff (openSquare y (3 * s)) ρ k → (∀ᵐ x ∂volume.restrict (openSquare y (3 * s)),
        lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) → IsH1 (openSquare y (3 * s)) u p →
      MemLp g 2 (volume.restrict (openSquare y (3 * s))) →
      MemLp q 2 (volume.restrict (openSquare y (3 * s))) →
      IsWeakSol (openSquare y (3 * s)) ρ k g q p →
      ∫ x in openSquare y s, ‖p x‖ ^ 2 ≤ θ * (∫ x in openSquare y (3 * s), ‖p x‖ ^ 2) +
        K * ((∫ x in openSquare y (3 * s), ‖g x‖ ^ 2) +
          (3 * s) ^ 2 * ∫ x in openSquare y (3 * s), q x ^ 2) := by
  obtain ⟨C, hC, hcacc⟩ := exists_caccioppoli_square hlam hlam1
  obtain ⟨M, hM, hcut⟩ := exists_cutoff
  obtain ⟨CR, hCR, hring⟩ := exists_ring_poincare
  set A := C * (M ^ 2 * CR) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A / (1 + A), C, by positivity, (div_lt_one (by positivity)).2 (by linarith), hC, ?_⟩
  intro y s ρ k u q p g hs hc hb hu hg hq h
  obtain ⟨ζ, z1, z2, z3, z4, z5⟩ := hcut y (6 / 5 * s) (14 / 5 * s) (by positivity) (by linarith)
  obtain ⟨c, hcr⟩ := hring y s u p hs hu
  set V := openSquare y (3 * s) with hVdef
  have hV : IsOpen V := Spaces.isOpen_openSquare _ _
  have : IsFiniteMeasure (volume.restrict V) := Spaces.isFiniteMeasure_openSquare _ _
  have hsV : openSquare y s ⊆ V := openSquare_mono y (by linarith)
  have zV : IsTest V ζ := z1.mono (openSquare_mono y (by linarith))
  have h1 := hcacc y (3 * s) ρ k u q p g (by positivity) hc hb hu hg hq h ζ zV z2 c
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) V := hu.gradMemLp.norm.integrable_sq
  set D := ∫ x in openSquare y s, ‖p x‖ ^ 2
  set D3 := ∫ x in V, ‖p x‖ ^ 2
  set G := ∫ x in V, ‖g x‖ ^ 2
  set S := ∫ x in V, q x ^ 2
  have hG0 : 0 ≤ G := integral_nonneg fun x => by positivity
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  have hQm : MeasurableSet (openSquare y s) := (Spaces.isOpen_openSquare _ _).measurableSet
  have e1 : ∫ x in V \ openSquare y s, ‖p x‖ ^ 2 = D3 - D := setIntegral_sdiff hQm ip hsV
  rw [e1] at hcr
  -- the left side
  have h2 : D ≤ ∫ x in V, ζ x ^ 2 * ‖p x‖ ^ 2 := by
    have e : D = ∫ x in openSquare y s, ζ x ^ 2 * ‖p x‖ ^ 2 := by
      refine setIntegral_congr_fun hQm fun x hx => ?_
      simp only [z3 x fun i => (hx i).le.trans (by linarith), one_pow, one_mul]
    rw [e]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun x => by positivity) hsV.eventuallyLE
    refine ip.mono' (((z1.continuous.pow 2).aestronglyMeasurable).mul ip.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (z2 x).1 (z2 x).2)
  -- the cutoff
  set R := openSquare y (14 / 5 * s) \ openSquare y (6 / 5 * s) with hR
  have hRm : MeasurableSet R := (Spaces.isOpen_openSquare _ _).measurableSet.diff
    (Spaces.isOpen_openSquare _ _).measurableSet
  have hRV : R ⊆ V := sdiff_subset.trans (openSquare_mono y (by linarith))
  have h3 : ∫ x in V, (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ M ^ 2 * CR * (D3 - D) := by
    have iu : IntegrableOn (fun x => (u x - c) ^ 2) V :=
      (hu.memLp.sub (memLp_const c)).integrable_sq
    calc _ ≤ ∫ x in V, R.indicator (fun x => (M / s) ^ 2 * (u x - c) ^ 2) x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
            ((iu.const_mul _).indicator hRm) (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ R
          · simp only [indicator_of_mem hx]
            rw [mul_comm]
            have : ‖∇ ζ x‖ ≤ M / s := (z5 x).trans (by gcongr; linarith)
            gcongr
          · simp only [indicator_of_notMem hx]
            have : ∇ ζ x = 0 := by
              by_cases h1 : x ∈ openSquare y (14 / 5 * s)
              · exact z4 x (by_contra fun h2 => hx ⟨h1, h2⟩)
              · exact z1.gradient_eq_zero_of_notMem h1
            simp [this]
      _ = (M / s) ^ 2 * ∫ x in R, (u x - c) ^ 2 := by
          rw [setIntegral_indicator hRm, inter_eq_right.2 hRV, integral_const_mul]
      _ ≤ (M / s) ^ 2 * (CR * s ^ 2 * (D3 - D)) := by gcongr
      _ = _ := by field_simp
  have h4 : D ≤ A * (D3 - D) + C * (G + (3 * s) ^ 2 * S) := by
    refine h2.trans (h1.trans ?_)
    calc _ ≤ C * (M ^ 2 * CR * (D3 - D) + G + (3 * s) ^ 2 * S) := by gcongr
      _ = _ := by rw [hA]; ring
  have h5 : 0 ≤ C * (G + (3 * s) ^ 2 * S) := by positivity
  have h6 : D ≤ (A * D3 + C * (G + (3 * s) ^ 2 * S)) / (1 + A) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h6.trans ?_
  rw [add_div, div_mul_eq_mul_div]
  gcongr
  exact div_le_self h5 (by linarith)

end PlanarDrift.Hoelder
