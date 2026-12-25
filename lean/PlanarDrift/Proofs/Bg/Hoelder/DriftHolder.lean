module

public import PlanarDrift.Statements.Bg.Regularity
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Bg.Hoelder.DriftEnergy
import PlanarDrift.Proofs.Bg.Hoelder.H1Lp
import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
import PlanarDrift.Proofs.Bg.Hoelder.Iterate
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Proof of `Bg.DriftHolder.Stmt` (nodes `b.hoelder.classical` and `b.local.max`, §6.4,
§9.2, §9.3): `Bg.InteriorHolder` with `ρ = 1`, `k = 0`, `g = u b₁`, `q = f - b₂·∇u`, `P =
4`, in the squares of side `l/4` around the points; the energy is bounded by Caccioppoli's
inequality and `g` by `Bg.H1Lp`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Hoelder

/-- The norm of `u b₁` in `L⁴` of a square. -/
theorem exists_drift_L4 : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (r B : ℝ) (b p : Plane → Plane)
    (u : Plane → ℝ), 0 < r → 0 ≤ B → AEStronglyMeasurable b (volume.restrict (openSquare z r)) →
    (∀ᵐ x ∂volume.restrict (openSquare z r), ‖b x‖ ≤ B) → IsH1 (openSquare z r) u p →
    MemLp (fun x => u x • b x) (ENNReal.ofReal 4) (volume.restrict (openSquare z r)) ∧
    (eLpNorm (fun x => u x • b x) (ENNReal.ofReal 4) (volume.restrict (openSquare z r))).toReal ≤
      C * B * r ^ (1 - 2 / 4 : ℝ) * (√(∫ x in openSquare z r, ‖p x‖ ^ 2) +
        r⁻¹ * √(∫ x in openSquare z r, u x ^ 2)) := by
  obtain ⟨C₀, h₀⟩ := Bg.H1Lp.proof 4 (by norm_num)
  refine ⟨max C₀ 1, by positivity, fun z r B b p u hr hB hbm hb hu => ?_⟩
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  set Q := openSquare z r
  have : IsFiniteMeasure (volume.restrict Q) := Spaces.isFiniteMeasure_openSquare _ _
  set m := ⨍ y in Q, u y
  set I := √(∫ x in Q, ‖p x‖ ^ 2) with hI
  set J := √(∫ x in Q, u x ^ 2) with hJ
  have hvol : volume.real Q = r ^ 2 := volume_real_openSquare z hr.le
  have hJ0 : 0 ≤ ∫ x in Q, u x ^ 2 := integral_nonneg fun x => by positivity
  have hm : |m| ≤ r⁻¹ * J := by
    have a := sq_setAverage_sub_le (c := 0) (subset_refl Q) (Spaces.volume_openSquare_ne_top z r)
      (by rw [hvol]; positivity) hu.memLp
    simp only [sub_zero] at a
    refine abs_le_of_sq_le_sq (a.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, Real.sq_sqrt hJ0, hvol, inv_pow]
  have h1 := h₀ z r u p hr hu
  rw [eLpNorm_two_eq_ofReal_sqrt hu.gradMemLp] at h1
  have e0 : (2 / 4 : ℝ) = 1 - 2 / 4 := by norm_num
  rw [e0] at h1
  set ρ := r ^ (1 - 2 / 4 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2 : eLpNorm (fun x => u x - m) (ENNReal.ofReal 4) (volume.restrict Q) ≤
      ENNReal.ofReal (C * ρ * I) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (p := C * ρ) (by positivity)]
    gcongr
    exact le_max_left _ _
  have h3 : eLpNorm (fun _ : Plane => m) (ENNReal.ofReal 4) (volume.restrict Q) ≤
      ENNReal.ofReal (ρ * (r⁻¹ * J)) := by
    rw [eLpNorm_const' _ (by simp) (by simp), Measure.restrict_apply_univ, volume_openSquare,
      ENNReal.toReal_ofReal (by norm_num), ← ENNReal.ofReal_pow hr.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (r ^ 2) ^ (1 / 4 : ℝ) = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, hρ]; norm_num
    rw [this]
    gcongr
    exact hm
  have mu := hu.memLp.aestronglyMeasurable
  have h4 : eLpNorm u (ENNReal.ofReal 4) (volume.restrict Q) ≤
      ENNReal.ofReal (C * ρ * (I + r⁻¹ * J)) := by
    have e : u = (fun x => u x - m) + fun _ => m := by ext x; simp
    conv_lhs => rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add h2 h3).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ρ * (r⁻¹ * J) ≤ C * (ρ * (r⁻¹ * J)) := le_mul_of_one_le_left (by positivity) hC1
    linarith
  have m4 : MemLp u (ENNReal.ofReal 4) (volume.restrict Q) :=
    h4.trans_lt ENNReal.ofReal_lt_top
  have h5 := memLp_drift_mul hbm hb m4
  refine ⟨h5, ?_⟩
  have h6 : eLpNorm (fun x => u x • b x) (ENNReal.ofReal 4) (volume.restrict Q) ≤
      ENNReal.ofReal B * eLpNorm u (ENNReal.ofReal 4) (volume.restrict Q) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul h5.aestronglyMeasurable ?_ _
    filter_upwards [hb] with x hx
    rw [norm_smul, mul_comm]
    gcongr
  have h7 := h6.trans (mul_le_mul_right h4 _)
  rw [← ENNReal.ofReal_mul hB] at h7
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h7).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The norm of `f - b₂·∇u` in `L²`. -/
theorem sqrt_integral_source_le {V : Set Plane} {b p : Plane → Plane} {f : Plane → ℝ} {B a c : ℝ}
    (hB0 : 0 ≤ B) (hb : AEStronglyMeasurable b (volume.restrict V))
    (hB : ∀ᵐ x ∂volume.restrict V, ‖b x‖ ≤ B) (hp : MemLp p 2 (volume.restrict V))
    (hf : MemLp f 2 (volume.restrict V)) (h1 : √(∫ x in V, f x ^ 2) ≤ a)
    (h2 : √(∫ x in V, ‖p x‖ ^ 2) ≤ c) :
    √(∫ x in V, (f x - ⟪b x, p x⟫) ^ 2) ≤ 2 * (a + B * c) := by
  have mb := memLp_drift_inner hb hB hp
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans h1
  have hc : 0 ≤ c := (Real.sqrt_nonneg _).trans h2
  have h1' := (Real.sqrt_le_left ha).1 h1
  have h2' := (Real.sqrt_le_left hc).1 h2
  have i1 : Integrable (fun x => f x ^ 2) (volume.restrict V) := hf.integrable_sq
  have i2 : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict V) := hp.norm.integrable_sq
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 : ∫ x in V, (f x - ⟪b x, p x⟫) ^ 2 ≤
      2 * (∫ x in V, f x ^ 2) + 2 * B ^ 2 * ∫ x in V, ‖p x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono_ae (hf.sub mb).integrable_sq ((i1.const_mul _).add (i2.const_mul _)) ?_
    filter_upwards [hB] with x hx
    have e1 : |⟪b x, p x⟫| ≤ B * ‖p x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have e2 := pow_le_pow_left₀ (abs_nonneg _) e1 2
    rw [sq_abs, mul_pow] at e2
    have e3 := sq_nonneg (f x + ⟪b x, p x⟫)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * B ^ 2)
  have h5 : 0 ≤ a * (B * c) := mul_nonneg ha (mul_nonneg hB0 hc)
  linarith only [h1', h3, h4, h5, sq_nonneg a, sq_nonneg (B * c)]

end Hoelder

open Hoelder

theorem Bg.DriftHolder.proof : Bg.DriftHolder.Stmt := by
  intro A₀
  obtain ⟨A, hA⟩ : ∃ A, A = max A₀ 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ le_max_right _ _
  obtain ⟨α, C₀, hα, hα1, hint⟩ := Bg.InteriorHolder.proof 1 4 one_pos le_rfl (by norm_num)
  obtain ⟨K, hK, hcacc⟩ := exists_drift_caccioppoli A
  obtain ⟨C₄, hC₄, hL4⟩ := exists_drift_L4
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C₀ 1 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := hC₁ ▸ lt_max_of_lt_right one_pos
  have hC01 : C₀ ≤ C₁ := hC₁ ▸ le_max_left _ _
  -- the bound for the right side in the squares of side `l/4`
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = √K + 2 * (1 + A * √K) + C₄ * A * (√K + 4) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨α, 32 * (C₁ * (4 + K₂)), hα, hα1, fun U b₁ b₂ p u f B hU hb₁ hb₂ hB hu hf h => ?_⟩
  have hBs {V : Set Plane} (hV : V ⊆ U) : ∀ᵐ x ∂volume.restrict V, ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B :=
    ae_restrict_of_ae_restrict_of_subset hV hB
  have hB0 (z : Plane) (l : ℝ) (hl : 0 < l) (hV : openSquare z l ⊆ U) : 0 ≤ B := by
    have : NeZero (volume.restrict (openSquare z l)) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero]; exact Spaces.volume_openSquare_ne_zero z hl⟩
    obtain ⟨x, hx, -⟩ := (hBs hV).exists
    exact (norm_nonneg _).trans hx
  have hw := isWeakSol_of_drift hb₁ hb₂ hB (fun y hy => by
    obtain ⟨l, hl, hsub⟩ := exists_closure_openSquare_subset hU hy
    exact ⟨l, hl, subset_closure.trans hsub, hu y l hsub, hf y l hsub⟩) h
  obtain ⟨v, hv1, hv2, hv3⟩ := hint U (fun _ => 1) (fun _ => 0) u (fun x => f x - ⟪b₂ x, p x⟫) p
    (fun x => u x • b₁ x) hU (isCoeff_one U) (ae_of_all _ fun x => by simp) hu (fun z l hsub => by
      have hs := subset_closure.trans hsub
      rcases le_or_gt l 0 with hl | hl
      · have : openSquare z l = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          linarith [hx 0, abs_nonneg (x 0 - z 0)]
        rw [this, Measure.restrict_empty]
        exact ⟨by simp [MemLp], by simp [MemLp]⟩
      · exact ⟨(hL4 z l B b₁ p u hl (hB0 z l hl hs) (hb₁.mono_set hs)
          ((hBs hs).mono fun x hx => hx.1) (hu z l hsub)).1, (hf z l hsub).sub
          (memLp_drift_inner (hb₂.mono_set hs) ((hBs hs).mono fun x hx => hx.2)
            (hu z l hsub).gradMemLp)⟩) hw
  refine ⟨v, hv1, hv2, fun z l N hl hsub hBA hN => ?_⟩
  have hs := subset_closure.trans hsub
  have hB0 := hB0 z l hl hs
  have hBA : B * l ≤ A := hBA.trans (hA ▸ le_max_left _ _)
  set V := openSquare z l with hVdef
  have huV := hu z l hsub
  have hfV := hf z l hsub
  have hW0 : 0 ≤ ∫ x in V, u x ^ 2 := integral_nonneg fun x => by positivity
  have hF0 : 0 ≤ ∫ x in V, f x ^ 2 := integral_nonneg fun x => by positivity
  set W := √(∫ x in V, u x ^ 2) with hW
  set F := √(∫ x in V, f x ^ 2) with hF
  have hW2 : 0 ≤ W := Real.sqrt_nonneg _
  have hF2 : 0 ≤ F := Real.sqrt_nonneg _
  have hW1 : 0 ≤ l⁻¹ * W := mul_nonneg (inv_nonneg.2 hl.le) hW2
  have hF1 : 0 ≤ l * F := mul_nonneg hl.le hF2
  have hNW : l⁻¹ * W ≤ N := by linarith only [hN, hF1]
  have hNF : l * F ≤ N := by linarith only [hN, hW1]
  have hN0 : 0 ≤ N := hW1.trans hNW
  -- the energy
  have hen : ∫ x in openSquare z (3 / 4 * l), ‖p x‖ ^ 2 ≤ K * N ^ 2 := by
    refine (hcacc z l b₁ b₂ p u f B hl hB0 hBA (hb₁.mono_set hs) (hb₂.mono_set hs) (hBs hs) huV hfV
      (isWeakSol_mono hw hU.measurableSet hs)).trans ?_
    have e1 : l⁻¹ ^ 2 * (∫ x in V, u x ^ 2) = (l⁻¹ * W) ^ 2 := by rw [mul_pow, Real.sq_sqrt hW0]
    have e2 : l ^ 2 * (∫ x in V, f x ^ 2) = (l * F) ^ 2 := by rw [mul_pow, Real.sq_sqrt hF0]
    rw [e1, e2, hN]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [add_sq]
    linarith only [mul_nonneg hW1 hF1]
  -- the squares of side `l/4`
  have local_bound {x₀ : Plane} (hx₀ : x₀ ∈ openSquare z (l / 2)) :
      ∀ x ∈ openSquare x₀ (l / 4 / 2), ∀ y ∈ openSquare x₀ (l / 4 / 2),
        |v x - v y| ≤ 4 * (C₁ * (4 + K₂)) * N * (‖x - y‖ / l) ^ α ∧
        |v x| ≤ C₁ * (4 + K₂) * N := by
    set r := l / 4 with hr
    have hr0 : 0 < r := div_pos hl four_pos
    have hrl : r ≤ l := by linarith only [hr, hl]
    have s1 : openSquare x₀ r ⊆ openSquare z (3 / 4 * l) := openSquare_subset fun i => by
      linarith only [hx₀ i, hr]
    have s2 : openSquare z (3 / 4 * l) ⊆ V := openSquare_mono z (by linarith only [hl])
    have s3 := s1.trans s2
    have hs' : closure (openSquare x₀ r) ⊆ U := (closure_mono s3).trans hsub
    have hsU := s3.trans hs
    have hur := hu x₀ r hs'
    have ip : IntegrableOn (fun x => ‖p x‖ ^ 2) V := huV.gradMemLp.norm.integrable_sq
    have a1 : √(∫ x in openSquare x₀ r, ‖p x‖ ^ 2) ≤ √K * N := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hK.le]
      exact (setIntegral_mono_set (ip.mono_set s2) (ae_of_all _ fun x => by positivity)
        s1.eventuallyLE).trans hen
    have a2 : √(∫ x in openSquare x₀ r, u x ^ 2) ≤ W := Real.sqrt_le_sqrt
      (setIntegral_mono_set huV.memLp.integrable_sq (ae_of_all _ fun x => by positivity)
        s3.eventuallyLE)
    have a3 : √(∫ x in openSquare x₀ r, f x ^ 2) ≤ F := Real.sqrt_le_sqrt
      (setIntegral_mono_set hfV.integrable_sq (ae_of_all _ fun x => by positivity)
        s3.eventuallyLE)
    have a4 : r⁻¹ * √(∫ x in openSquare x₀ r, u x ^ 2) ≤ 4 * N := by
      calc _ ≤ r⁻¹ * W := mul_le_mul_of_nonneg_left a2 (inv_nonneg.2 hr0.le)
        _ = 4 * (l⁻¹ * W) := by rw [hr]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hNW (by norm_num)
    have hBr : B * r ≤ A := (mul_le_mul_of_nonneg_left hrl hB0).trans hBA
    have hKN : 0 ≤ √K * N := mul_nonneg (Real.sqrt_nonneg _) hN0
    -- the source
    have b1 : r * √(∫ x in openSquare x₀ r, (f x - ⟪b₂ x, p x⟫) ^ 2) ≤
        2 * (1 + A * √K) * N := by
      have := sqrt_integral_source_le hB0 (hb₂.mono_set hsU)
        ((hBs hsU).mono fun x hx => hx.2) hur.gradMemLp (hf x₀ r hs') a3 a1
      calc _ ≤ r * (2 * (F + B * (√K * N))) := mul_le_mul_of_nonneg_left this hr0.le
        _ = 2 * (r * F + B * r * (√K * N)) := by ring
        _ ≤ 2 * (N + A * (√K * N)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              ((mul_le_mul_of_nonneg_right hrl hF2).trans hNF)
              (mul_le_mul_of_nonneg_right hBr hKN)) zero_le_two
        _ = _ := by ring
    -- the field
    have b2 : r ^ (1 - 2 / 4 : ℝ) * (eLpNorm (fun x => u x • b₁ x) (ENNReal.ofReal 4)
        (volume.restrict (openSquare x₀ r))).toReal ≤ C₄ * A * (√K + 4) * N := by
      have := (hL4 x₀ r B b₁ p u hr0 hB0 (hb₁.mono_set hsU)
        ((hBs hsU).mono fun x hx => hx.1) hur).2
      have e : r ^ (1 - 2 / 4 : ℝ) * r ^ (1 - 2 / 4 : ℝ) = r := by
        rw [← Real.rpow_add hr0]; norm_num
      have hρ : 0 ≤ r ^ (1 - 2 / 4 : ℝ) := Real.rpow_nonneg hr0.le _
      calc _ ≤ r ^ (1 - 2 / 4 : ℝ) * (C₄ * B * r ^ (1 - 2 / 4 : ℝ) * (√K * N + 4 * N)) :=
            mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add a1 a4)
              (mul_nonneg (mul_nonneg hC₄.le hB0) hρ))) hρ
        _ = C₄ * (B * (r ^ (1 - 2 / 4 : ℝ) * r ^ (1 - 2 / 4 : ℝ))) * ((√K + 4) * N) := by ring
        _ ≤ C₄ * A * ((√K + 4) * N) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBr hC₄.le)
              (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (by norm_num)) hN0)
        _ = _ := by ring
    intro x hx y hy
    obtain ⟨c1, c2⟩ := hv3 x₀ r _ hr0 hs' rfl x hx y hy
    set N' := √(∫ x in openSquare x₀ r, ‖p x‖ ^ 2) +
      r * √(∫ x in openSquare x₀ r, (f x - ⟪b₂ x, p x⟫) ^ 2) +
      r ^ (1 - 2 / 4 : ℝ) * (eLpNorm (fun x => u x • b₁ x) (ENNReal.ofReal 4)
        (volume.restrict (openSquare x₀ r))).toReal with hN'
    have hN'0 : 0 ≤ N' := add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr0.le (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hr0.le _) ENNReal.toReal_nonneg)
    have hN'1 : N' ≤ K₂ * N := by rw [hK₂]; linarith only [hN', a1, b1, b2]
    constructor
    · have hd : 0 ≤ ‖x - y‖ / l := div_nonneg (norm_nonneg _) hl.le
      have hdα : 0 ≤ (‖x - y‖ / l) ^ α := Real.rpow_nonneg hd _
      have e : (‖x - y‖ / r) ^ α ≤ 4 * (‖x - y‖ / l) ^ α := by
        have : ‖x - y‖ / r = 4 * (‖x - y‖ / l) := by rw [hr]; ring
        rw [this, Real.mul_rpow (by norm_num) hd]
        refine mul_le_mul_of_nonneg_right ?_ hdα
        simpa using Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num) hα1.le
      calc _ ≤ C₀ * N' * (‖x - y‖ / r) ^ α := c1
        _ ≤ C₁ * (K₂ * N) * (4 * (‖x - y‖ / l) ^ α) :=
            mul_le_mul (mul_le_mul hC01 hN'1 hN'0 hC₁0.le) e
              (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr0.le) _)
              (mul_nonneg hC₁0.le (mul_nonneg hK₂0 hN0))
        _ ≤ C₁ * ((4 + K₂) * N) * (4 * (‖x - y‖ / l) ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (by norm_num)) hN0) hC₁0.le) (mul_nonneg (by norm_num) hdα)
        _ = _ := by ring
    · refine c2.trans ?_
      calc _ ≤ C₁ * (4 * N + K₂ * N) := mul_le_mul hC01 (add_le_add a4 hN'1)
            (add_nonneg (mul_nonneg (inv_nonneg.2 hr0.le) (Real.sqrt_nonneg _)) hN'0) hC₁0.le
        _ = _ := by ring
  set T := C₁ * (4 + K₂) with hT
  have hT0 : 0 ≤ T := mul_nonneg hC₁0.le (add_nonneg (by norm_num) hK₂0)
  intro x hx y hy
  have bx := (local_bound hx x (self_mem_openSquare x (by positivity)) x
    (self_mem_openSquare x (by positivity))).2
  have hy' := (local_bound hy y (self_mem_openSquare y (by positivity)) y
    (self_mem_openSquare y (by positivity))).2
  have hTN : 0 ≤ T * N := mul_nonneg hT0 hN0
  have hdα : 0 ≤ (‖x - y‖ / l) ^ α := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hl.le) _
  refine ⟨by linarith only [bx, hTN], ?_⟩
  by_cases hxy : y ∈ openSquare x (l / 4 / 2)
  · refine (local_bound hx x (self_mem_openSquare x (by positivity)) y hxy).1.trans ?_
    linarith only [mul_nonneg hTN hdα]
  · simp only [openSquare, Set.mem_ofPred_eq, not_forall, not_lt] at hxy
    obtain ⟨i, hi⟩ := hxy
    have h1 : l / 16 ≤ ‖x - y‖ := by
      have := abs_apply_le_norm (x - y) i
      rw [PiLp.sub_apply, abs_sub_comm] at this
      linarith only [this, hi]
    have h2 : 1 ≤ 16 * (‖x - y‖ / l) ^ α := by
      have h3 : 1 ≤ 16 * (‖x - y‖ / l) := by
        rw [← mul_div_assoc, le_div_iff₀ hl]; linarith only [h1]
      calc (1 : ℝ) ≤ (16 * (‖x - y‖ / l)) ^ α := Real.one_le_rpow h3 hα.le
        _ = 16 ^ α * (‖x - y‖ / l) ^ α := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hdα
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 16) (by norm_num) hα1.le
    calc _ ≤ |v x| + |v y| := abs_sub _ _
      _ ≤ 2 * (T * N) * 1 := by linarith only [bx, hy']
      _ ≤ 2 * (T * N) * (16 * (‖x - y‖ / l) ^ α) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hTN)
      _ = _ := by ring

end PlanarDrift
