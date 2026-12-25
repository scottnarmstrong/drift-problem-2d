module

public import PlanarDrift.Statements.Flow.Square
public import PlanarDrift.Proofs.Elliptic.Norms.Gradient
public import PlanarDrift.Proofs.Elliptic.Norms.Product
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.DriftTested.Stmt` (`u.s7.drifttested`, (7.2), §7.1): the pairing of the
norms of orders `1/10` and `-1/10`, after a multiplication by a field with a small Hölder norm. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace FlowSquare

variable {z : Plane} {l : ℝ}

/-- A field with a finite Hölder norm is continuous. -/
theorem continuousOn_of_holderNorm {e : Plane → Plane} {δ : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ)
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal δ) : ContinuousOn e (openSquare z l) := by
  intro x hx
  have h := fun y hy => (Norms.holderNorm_bounds hl hδ he).2 y hy x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : Plane => δ * (‖y - x‖ / l) ^ (1 / 8 : ℝ) :=
    continuous_const.mul (((continuous_id.sub continuous_const).norm.div_const l).rpow_const
      fun _ => .inr (by norm_num))
  have h0 := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := openSquare z l))
  simp only [sub_self, norm_zero, zero_div] at h0
  rw [Real.zero_rpow (by norm_num), mul_zero] at h0
  exact squeeze_zero' (.of_forall fun y => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy => h y hy) h0

/-- (6.12) for the product of a function and a field. -/
theorem exists_posNorm_smul : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ), 0 < l →
    ∀ e : Plane → Plane, holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K → ∀ φ : Plane → ℝ,
      posNorm (1 / 10) z l (fun x => φ x • e x) ≤
        ENNReal.ofReal (C * K) * posNorm (1 / 10) z l φ := by
  obtain ⟨C, hC, h⟩ := TK.Product.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨C, hC, fun z l K hl e he φ => ?_⟩
  have hs : ∀ x y : Plane, ContinuousLinearMap.toSpanSingleton ℝ (e x) -
      ContinuousLinearMap.toSpanSingleton ℝ (e y) =
        ContinuousLinearMap.toSpanSingleton ℝ (e x - e y) := fun x y => by ext; simp
  have := (h ℝ Plane z l K hl (fun x => ContinuousLinearMap.toSpanSingleton ℝ (e x)) (by
    simpa only [holderNorm, hs, ← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton] using he)
    φ).1
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using this

/-- The pairing of a field of order `-1/10` with the product of a function of order `9/10` and a
field with a small Hölder norm. -/
theorem exists_pairing : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ), 0 < l → 0 ≤ K →
    ∀ e : Plane → Plane, holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
    ∀ (φ : Plane → ℝ) (q G : Plane → Plane), IsH1 (openSquare z l) φ q →
      MemLp G 2 (volume.restrict (openSquare z l)) →
      |∫ x in openSquare z l, φ x * ⟪e x, G x⟫| ≤ C * l ^ 2 * K *
        (negNorm (1 / 10) z l G).toReal * (funNorm (1 / 10) z l φ q).toReal := by
  obtain ⟨C, hC, h⟩ := exists_posNorm_smul
  obtain ⟨C', hC', h'⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C * C', by positivity, fun z l K hl hK e he φ q G hφ hG => ?_⟩
  have h1 : posNorm (1 / 10) z l (fun x => φ x • e x) ≤
      ENNReal.ofReal (C * K) * (ENNReal.ofReal C' * funNorm (1 / 10) z l φ q) :=
    (h z l K hl e he φ).trans (by gcongr; exact (h' z l hl φ q hφ).1)
  have hf := Norms.funNorm_ne_top hl (1 / 10) hφ
  have h2 := FracNorms.pairing_abs_le hl (1 / 10) (G := G) (ne_top_of_le_ne_top (by finiteness) h1)
  have h3 := ENNReal.toReal_mono (by
    have := Norms.negNorm_ne_top hl (1 / 10) hG
    finiteness) (h2.trans (mul_le_mul_right h1 _))
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h3
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * K)] at h3
  rw [Hoelder.setIntegral_eq_sq_mul hl, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l ^ 2)]
  have h4 : (fun x => φ x * ⟪e x, G x⟫) = fun x => ⟪G x, φ x • e x⟫ := by
    ext x; rw [real_inner_smul_right, real_inner_comm]
  rw [h4]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ l ^ 2)
    _ = _ := by ring

/-- The gradient part of the norm of order `9/10`. -/
theorem mul_negNorm_toReal_le (hl : 0 < l) {v : Plane → ℝ} {p : Plane → Plane}
    (hv : IsH1 (openSquare z l) v p) :
    l * (negNorm (1 / 10) z l p).toReal ≤ (funNorm (1 / 10) z l v p).toReal := by
  have := ENNReal.toReal_mono (Norms.funNorm_ne_top hl (1 / 10) hv)
    (le_add_self : ENNReal.ofReal l * negNorm (1 / 10) z l p ≤ funNorm (1 / 10) z l v p)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le] at this

end FlowSquare

open FlowSquare

/-- `u.s7.drifttested`, (7.2), §7.1. -/
theorem Flow.DriftTested.proof : Flow.DriftTested.Stmt := by
  obtain ⟨C, hC, h⟩ := exists_pairing
  refine ⟨3 * C, by positivity, fun z l δ e v φ p q hl hδ he hv hφ => ?_⟩
  set V := (funNorm (1 / 10) z l v p).toReal
  set F := (funNorm (1 / 10) z l φ q).toReal
  have key : ∀ (v φ : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare z l) v p →
      IsH1 (openSquare z l) φ q → |∫ x in openSquare z l, φ x * ⟪e x, p x⟫| ≤
        C * l * δ * (funNorm (1 / 10) z l v p).toReal * (funNorm (1 / 10) z l φ q).toReal := by
    intro v φ p q hv hφ
    refine (h z l δ hl hδ e he φ q p hφ hv.gradMemLp).trans ?_
    calc _ = C * l * δ * (l * (negNorm (1 / 10) z l p).toReal) *
          (funNorm (1 / 10) z l φ q).toReal := by ring
      _ ≤ _ := by gcongr; exact mul_negNorm_toReal_le hl hv
  have hm : MemLp e ∞ (volume.restrict (openSquare z l)) :=
    MemLp.of_bound ((continuousOn_of_holderNorm hl hδ he).aestronglyMeasurable
      (Norms.isOpen_openSquare z l).measurableSet) δ
      ((ae_restrict_iff' (Norms.isOpen_openSquare z l).measurableSet).2
        (.of_forall (Norms.holderNorm_bounds hl hδ he).1))
  have hint : ∀ (φ : Plane → ℝ) (p : Plane → Plane), MemLp φ 2 (volume.restrict (openSquare z l)) →
      MemLp p 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => φ x * ⟪e x, p x⟫) (volume.restrict (openSquare z l)) := by
    intro φ p hφ hp
    have := hφ.integrable_mul (MemLp.of_le_mul (c := δ) (g := p) (f := fun x => ⟪e x, p x⟫) hp
      (hm.aestronglyMeasurable.inner hp.aestronglyMeasurable) ?_)
    · exact this
    · refine (ae_restrict_iff' (Norms.isOpen_openSquare z l).measurableSet).2 (.of_forall
        fun x hx => (norm_inner_le_norm _ _).trans ?_)
      gcongr
      exact (Norms.holderNorm_bounds hl hδ he).1 x hx
  have h1 : ∫ x in openSquare z l, ⟪e x, φ x • p x + v x • q x⟫ =
      (∫ x in openSquare z l, φ x * ⟪e x, p x⟫) + ∫ x in openSquare z l, v x * ⟪e x, q x⟫ := by
    rw [← integral_add (hint φ p hφ.memLp hv.gradMemLp) (hint v q hv.memLp hφ.gradMemLp)]
    simp only [inner_add_right, real_inner_smul_right]
  have k1 := key v φ p q hv hφ
  have k2 := key φ v q p hφ hv
  rw [h1]
  have := abs_add_le (∫ x in openSquare z l, φ x * ⟪e x, p x⟫)
    (∫ x in openSquare z l, v x * ⟪e x, q x⟫)
  change |∫ x in openSquare z l, φ x * ⟪e x, p x⟫| ≤ C * l * δ * V * F at k1
  change |∫ x in openSquare z l, v x * ⟪e x, q x⟫| ≤ C * l * δ * F * V at k2
  linarith

end PlanarDrift

end
