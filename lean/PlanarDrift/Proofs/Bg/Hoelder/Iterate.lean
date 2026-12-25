module

public import PlanarDrift.Defs.Coarse
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Bg.Hoelder.Decay
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Local
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PlanarDrift.Proofs.Elliptic.CoeffMono

/-! The energy of a solution of `-∇·(𝐚∇u) = ∇·g + q` in a square decays like a power of the side.
Tool for `Bg.InteriorHolder` (§6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Hoelder

theorem isWeakSol_mono {V W : Set Plane} {ρ k q : Plane → ℝ}
    {g p : Plane → Plane} (h : IsWeakSol V ρ k g q p) (hV : MeasurableSet V) (hW : W ⊆ V) :
    IsWeakSol W ρ k g q p := fun φ hφ => by
  have e := h φ (hφ.mono hW)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hW fun x hx => by
      rw [hφ.gradient_eq_zero_of_notMem hx.2, inner_zero_right],
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hW fun x hx => by
      rw [hφ.gradient_eq_zero_of_notMem hx.2, hφ.eq_zero_of_notMem hx.2, inner_zero_right,
        mul_zero, sub_zero]] at e
  exact e

/-- Hölder's inequality for the field `g` in a small square. -/
theorem integral_sq_le_of_memLp {P : ℝ} (hP : 2 < P) {V : Set Plane} {g : Plane → Plane}
    (hg : MemLp g (ENNReal.ofReal P) (volume.restrict V)) {y : Plane} {r : ℝ} (hr : 0 < r)
    (hV : openSquare y r ⊆ V) : ∫ x in openSquare y r, ‖g x‖ ^ 2 ≤
      (r ^ (1 - 2 / P) * (eLpNorm g (ENNReal.ofReal P) (volume.restrict V)).toReal) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have : IsFiniteMeasure (volume.restrict (openSquare y r)) := Spaces.isFiniteMeasure_openSquare _ _
  have hle : volume.restrict (openSquare y r) ≤ volume.restrict V := Measure.restrict_mono hV le_rfl
  have h2P : (2 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hP.le
  have m := (hg.mono_measure hle).mono_exponent h2P
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2P m.aestronglyMeasurable
  rw [eLpNorm_two_eq_ofReal_sqrt m, Measure.restrict_apply_univ, volume_openSquare,
    ENNReal.toReal_ofReal hP0.le] at h1
  have h2 := h1.trans (mul_le_mul_left (eLpNorm_mono_measure g hle) _)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top (by finiteness)) h2
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
    mul_comm] at h3
  have e : ((2 : ℕ) : ℝ) * (1 / (2 : ℝ≥0∞).toReal - 1 / P) = 1 - 2 / P := by
    simp; ring
  rw [e] at h3
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (integral_nonneg fun x => by positivity)] at h4

/-- The iteration over the sides `3^{-j} l / 2`. -/
private theorem exists_decay_of_step {θ K β : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 < K)
    (hβ0 : 0 < β) : ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧ ∀ (E : ℝ → ℝ) (l M : ℝ), 0 < l → 0 ≤ M →
      (∀ s t, 0 < s → s ≤ t → t ≤ l / 2 → E s ≤ E t) → E (l / 2) ≤ M →
      (∀ t, 0 < t → t ≤ 1 → E (1 / 3 * t * (l / 2)) ≤
        θ * E (t * (l / 2)) + 2 * K * ((t ^ β) ^ 2 * M)) →
      ∀ s, 0 < s → s ≤ l / 2 → E s ≤ C * M * (s / l) ^ a := by
  set τ : ℝ := ((1 / 3 : ℝ) ^ β) ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    have : (1 / 3 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ0
    exact pow_lt_one₀ (by positivity) this two_ne_zero
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 + max θ τ) / 2 := ⟨_, rfl⟩
  have hmax : max θ τ < 1 := max_lt hθ1 hτ1
  have hmax0 : 0 < max θ τ := lt_max_of_lt_left hθ
  have hκ1 : κ < 1 := by rw [hκ]; linarith
  have hκ2 : 1 / 2 < κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hθκ : θ < κ := by rw [hκ]; linarith [le_max_left θ τ]
  have hτκ : τ ≤ κ := by rw [hκ]; linarith [le_max_right θ τ]
  obtain ⟨a, ha⟩ : ∃ a, a = Real.logb (1 / 3) κ := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hκ0 hκ1
  have hκa : (1 / 3 : ℝ) ^ a = κ := ha ▸ Real.rpow_logb (by norm_num) (by norm_num) hκ0
  have ha1 : a < 1 := by
    by_contra h
    have := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 3) (by norm_num) (by norm_num) (not_lt.1 h)
    rw [hκa, Real.rpow_one] at this
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + 2 * K / (κ - θ) := ⟨_, rfl⟩
  have hκθ : 0 < κ - θ := by linarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith [div_pos (mul_pos two_pos hK) hκθ]
  have hL0 : 0 < L := by linarith
  have hLK : θ * L + 2 * K ≤ L * κ := by
    have : L * (κ - θ) = (κ - θ) + 2 * K := by rw [hL]; field_simp
    linarith
  refine ⟨a, 2 * L * κ⁻¹, ha0, ha1, by positivity, ?_⟩
  intro E l M hl hM hmono hE0 hstep s hs hsl
  have it (j : ℕ) : E ((1 / 3) ^ j * (l / 2)) ≤ L * κ ^ j * M := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul, pow_zero, mul_one]
      exact hE0.trans (le_mul_of_one_le_left hM hL1)
    | succ j ih =>
      have f := hstep ((1 / 3) ^ j) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hτj : (((1 / 3 : ℝ) ^ j) ^ β) ^ 2 = τ ^ j := by
        rw [hτ, ← Real.rpow_natCast (1 / 3) j, ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
      rw [hτj] at f
      have hτκj : τ ^ j ≤ κ ^ j := pow_le_pow_left₀ hτ0.le hτκ j
      rw [pow_succ' (1 / 3 : ℝ) j]
      calc _ ≤ _ := f
        _ ≤ θ * (L * κ ^ j * M) + 2 * K * (κ ^ j * M) := by gcongr
        _ = (θ * L + 2 * K) * (κ ^ j * M) := by ring
        _ ≤ (L * κ) * (κ ^ j * M) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (x := s / (l / 2)) (y := 1 / 3)
    (by positivity) ((div_le_one (by positivity)).2 hsl) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by positivity)] at hj2
  have ht1 : (1 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (hmono _ _ hs hj2 (mul_le_of_le_one_left (by positivity) ht1)).trans ((it j).trans ?_)
  have h1 : κ ^ (j + 1) ≤ 2 * (s / l) ^ a := by
    calc κ ^ (j + 1) = ((1 / 3 : ℝ) ^ (j + 1)) ^ a := by
          rw [← hκa, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (s / (l / 2)) ^ a := Real.rpow_le_rpow (by positivity) hj1.le ha0.le
      _ = 2 ^ a * (s / l) ^ a := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; field_simp
      _ ≤ _ := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) ha1.le
  calc L * κ ^ j * M = L * κ⁻¹ * M * κ ^ (j + 1) := by rw [pow_succ]; field_simp
    _ ≤ L * κ⁻¹ * M * (2 * (s / l) ^ a) := by gcongr
    _ = _ := by ring

/-- The energy in a small square. -/
theorem exists_energy_decay {lam P : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hP : 2 < P) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (z : Plane) (l N : ℝ) (ρ k u q : Plane → ℝ)
      (p g : Plane → Plane), 0 < l → IsCoeff (openSquare z l) ρ k →
      (∀ᵐ x ∂volume.restrict (openSquare z l), lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) →
      IsH1 (openSquare z l) u p →
      MemLp g (ENNReal.ofReal P) (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare z l)) → IsWeakSol (openSquare z l) ρ k g q p →
      N = √(∫ x in openSquare z l, ‖p x‖ ^ 2) + l * √(∫ x in openSquare z l, q x ^ 2) +
          l ^ (1 - 2 / P) *
            (eLpNorm g (ENNReal.ofReal P) (volume.restrict (openSquare z l))).toReal →
      ∀ y ∈ openSquare z (l / 2), ∀ s, 0 < s → s ≤ l / 2 →
        ∫ x in openSquare y s, ‖p x‖ ^ 2 ≤ C * N ^ 2 * (s / l) ^ (2 * α) := by
  obtain ⟨θ, K, hθ, hθ1, hK, hfill⟩ := exists_hole_filling hlam hlam1
  have hP0 : 0 < P := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 - 2 / P := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ, sub_pos, div_lt_one hP0]; exact hP
  have hβ1 : β ≤ 1 := by rw [hβ]; linarith [div_pos two_pos hP0]
  obtain ⟨a, C, ha0, ha1, hC, hdecay⟩ := exists_decay_of_step hθ hθ1 hK hβ0
  refine ⟨a / 2, C, by positivity, by linarith, hC, ?_⟩
  intro z l N ρ k u q p g hl hc hb hu hg hq h hN y hy
  have e : 2 * (a / 2) = a := by ring
  rw [e]
  set V := openSquare z l with hVdef
  have hVm : MeasurableSet V := (Spaces.isOpen_openSquare _ _).measurableSet
  have hG0 : 0 ≤ (eLpNorm g (ENNReal.ofReal P) (volume.restrict V)).toReal := ENNReal.toReal_nonneg
  have hgsq {r : ℝ} (hr : 0 < r) (hV : openSquare y r ⊆ V) := integral_sq_le_of_memLp hP hg hr hV
  rw [← hβ] at hN hgsq
  set G := (eLpNorm g (ENNReal.ofReal P) (volume.restrict V)).toReal
  have hE0 : 0 ≤ ∫ x in V, ‖p x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hS0 : 0 ≤ ∫ x in V, q x ^ 2 := integral_nonneg fun x => by positivity
  have n1 : 0 ≤ √(∫ x in V, ‖p x‖ ^ 2) := Real.sqrt_nonneg _
  have n2 : 0 ≤ l * √(∫ x in V, q x ^ 2) := by positivity
  have n3 : 0 ≤ l ^ β * G := by positivity
  have N1 : ∫ x in V, ‖p x‖ ^ 2 ≤ N ^ 2 := by
    rw [← Real.sq_sqrt hE0]; exact pow_le_pow_left₀ n1 (by rw [hN]; linarith) 2
  have N2 : l ^ 2 * ∫ x in V, q x ^ 2 ≤ N ^ 2 := by
    rw [← Real.sq_sqrt hS0, ← mul_pow]; exact pow_le_pow_left₀ n2 (by rw [hN]; linarith) 2
  have N3 : (l ^ β * G) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ n3 (by rw [hN]; linarith) 2
  clear hN n1 n2 n3
  have sub (r : ℝ) (hr : r ≤ l / 2) : openSquare y r ⊆ V := openSquare_subset fun i => by
    linarith [hy i]
  have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) V := hu.gradMemLp.norm.integrable_sq
  have h2P : (2 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hP.le
  have : IsFiniteMeasure (volume.restrict V) := Spaces.isFiniteMeasure_openSquare _ _
  have hg2 := hg.mono_exponent h2P
  refine hdecay (fun s => ∫ x in openSquare y s, ‖p x‖ ^ 2) l (N ^ 2) hl (sq_nonneg N)
    (fun s t _ hst ht => ?_) ?_ fun t ht0 ht1 => ?_
  · exact setIntegral_mono_set (ip.mono_set (sub _ ht)) (ae_of_all _ fun x => by positivity)
      (openSquare_mono y hst).eventuallyLE
  · exact (setIntegral_mono_set ip (ae_of_all _ fun x => by positivity)
      (sub _ le_rfl).eventuallyLE).trans N1
  have htl : 0 < t * (l / 2) := by positivity
  have e : 3 * (1 / 3 * t * (l / 2)) = t * (l / 2) := by ring
  have hs3 := sub (t * (l / 2)) (mul_le_of_le_one_left (by positivity) ht1)
  have hle := Measure.restrict_mono hs3 (le_refl (volume : Measure Plane))
  have f := hfill y (1 / 3 * t * (l / 2)) ρ k u q p g (by positivity)
  rw [e] at f
  have f := f (IsCoeff.mono hc hs3) (ae_restrict_of_ae_restrict_of_subset hs3 hb)
    (hu.mono (Spaces.isOpen_openSquare _ _) hs3) (hg2.mono_measure hle)
    (hq.mono_measure hle) (isWeakSol_mono h hVm hs3)
  have g1 : ∫ x in openSquare y (t * (l / 2)), ‖g x‖ ^ 2 ≤ (t ^ β) ^ 2 * N ^ 2 := by
    refine (hgsq htl hs3).trans ?_
    calc _ ≤ ((t * l) ^ β * G) ^ 2 := by gcongr; linarith
      _ = (t ^ β) ^ 2 * (l ^ β * G) ^ 2 := by rw [Real.mul_rpow ht0.le hl.le]; ring
      _ ≤ _ := by gcongr
  have g2 : (t * (l / 2)) ^ 2 * ∫ x in openSquare y (t * (l / 2)), q x ^ 2 ≤
      (t ^ β) ^ 2 * N ^ 2 := by
    have h1 : ∫ x in openSquare y (t * (l / 2)), q x ^ 2 ≤ ∫ x in V, q x ^ 2 :=
      setIntegral_mono_set hq.integrable_sq (ae_of_all _ fun x => by positivity)
        hs3.eventuallyLE
    have h2 : t ≤ t ^ β := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1
    calc _ ≤ (t ^ β * l) ^ 2 * ∫ x in V, q x ^ 2 := by gcongr; linarith
      _ = (t ^ β) ^ 2 * (l ^ 2 * ∫ x in V, q x ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine f.trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add g1 g2) hK.le
  linarith

end PlanarDrift.Hoelder
