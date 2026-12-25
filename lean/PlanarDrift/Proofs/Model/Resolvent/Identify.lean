module

public import PlanarDrift.Proofs.Model.Resolvent.UniqueMain
import PlanarDrift.Proofs.Bg.Basic.Square

/-! A `C¹` solution of `(r⁻²+𝓛)v = r⁻²g` of small exponential growth is `P_r g`, at every point.
This is used for `Resolvent.Poly` (§7.4) and for `Resolvent.Equation` (§7.3). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Res

variable {η r θ : ℝ} {b : Plane → Plane}

theorem memLp_square_of_growth {f : Plane → ℝ} {B κ : ℝ} (hf : AEStronglyMeasurable f volume)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hfB : ∀ᵐ x, |f x| ≤ B * Real.exp (κ * ‖x‖)) (l : ℝ) :
    MemLp f 2 (volume.restrict (openSquare 0 l)) := by
  have := Spaces.isFiniteMeasure_openSquare 0 l
  refine MemLp.of_bound hf.restrict (B * Real.exp (κ * l)) ?_
  refine (ae_restrict_iff' (Spaces.isOpen_openSquare 0 l).measurableSet).2 (hfB.mono ?_)
  intro x hx hxl
  have h1 := Basic.norm_sub_le_of_mem hxl
  rw [sub_zero] at h1
  exact hx.trans (by gcongr)

/-- For each `η`, `r` there is a rate `κ` for which functions of the growth `e^{κ|x|}` are
integrable, and the resolvent is the only solution of this growth. -/
theorem exists_identify (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ (g : Plane → ℝ) (B : ℝ), AEStronglyMeasurable g volume →
      (∀ᵐ x, |g x| ≤ B * Real.exp (κ * ‖x‖)) → ∀ x, Integrable g (resolventLaw η b r x)) ∧
    ∀ (g v : Plane → ℝ) (B : ℝ), AEStronglyMeasurable g volume → ContDiff ℝ 1 v →
      (∀ᵐ x, |g x| ≤ B * Real.exp (κ * ‖x‖)) → (∀ x, |v x| ≤ B * Real.exp (κ * ‖x‖)) →
      IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * g x) v (∇ v) →
      v = resolventMean η b r g := by
  obtain ⟨C, c₁, hc₁, hS⟩ := Resolvent.Solves.proof (η * r)
  obtain ⟨c₂, hc₂, hU⟩ := exists_unique_drift (η * r)
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  have hκ : 0 < c / r := by positivity
  have e : ∀ {a B : ℝ} (x : Plane), 0 ≤ B → c ≤ a →
      B * Real.exp (c / r * ‖x‖) ≤ B * Real.exp (a * ‖x - 0‖ / r) := fun {a B} x hB ha => by
    rw [sub_zero, div_mul_eq_mul_div]
    gcongr
  have pos : ∀ {g : Plane → ℝ} {B : ℝ}, (∀ᵐ x, |g x| ≤ B * Real.exp (c / r * ‖x‖)) → 0 ≤ B := by
    intro g B h
    obtain ⟨x, hx⟩ := h.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  refine ⟨c / r, hκ, fun g B hg hgB => ?_, fun g v B hg hv hgB hvB hw => ?_⟩
  · exact (hS η r b hη hr le_rfl hb hb1 g 0 B hg
      (hgB.mono fun x hx => hx.trans (e x (pos hgB) (min_le_left _ _)))).1
  · have hB := pos hgB
    obtain ⟨-, u1, u2, u3⟩ := hS η r b hη hr le_rfl hb hb1 g 0 B hg
      (hgB.mono fun x hx => hx.trans (e x hB (min_le_left _ _)))
    -- the bound of `P_r g` with the smaller rate: the theorem at the point `x` itself
    have hub : ∀ x, |resolventMean η b r g x| ≤ C * B * Real.exp (c / r * ‖x‖) := by
      intro x
      have h1 := ((hS η r b hη hr le_rfl hb hb1 g x (B * Real.exp (c / r * ‖x‖)) hg
        (hgB.mono fun y hy => ?_)).2.2.1 x).1
      · simpa [mul_assoc] using h1
      · refine hy.trans ?_
        have h2 := exp_weight_le hκ.le x y 0
        rw [sub_zero, sub_zero, norm_sub_rev x y] at h2
        rw [mul_assoc]
        have h3 : c / r * ‖y - x‖ ≤ c₁ * ‖y - x‖ / r := by
          rw [div_mul_eq_mul_div]
          gcongr
          exact min_le_left _ _
        gcongr
        exact h2.trans (by gcongr)
    have hv1 := isH1Loc_of_contDiff hv
    have hu1 := isH1Loc_of_contDiff u1
    have h0 : v - resolventMean η b r g =ᵐ[volume] 0 := by
      refine hU η r b hη hr le_rfl hb hb1 _ _ 0 (B + |C| * B) (hv1.sub hu1)
        (.of_forall fun x => ?_) (weak_of_squares fun l _ => ?_)
      · refine le_trans ?_ (e x (by positivity) (min_le_right _ _))
        rw [add_mul]
        refine (abs_sub _ _).trans (add_le_add (hvB x) ((hub x).trans ?_))
        gcongr
        exact le_abs_self C
      · have hgl := (memLp_square_of_growth hg hB hκ.le hgB l).const_mul (r ^ 2)⁻¹
        have := weak_sub (θ := (r ^ 2)⁻¹) (θ' := (r ^ 2)⁻¹) hb hb1 (isH1_square hv1 0 l)
          (isH1_square hu1 0 l) hgl hgl (weak_restrict hw) (weak_restrict u3)
        refine fun φ hφ => (this φ hφ).trans (integral_congr_ae (.of_forall fun x => ?_))
        simp
    exact (hv.continuous.ae_eq_iff_eq volume u1.continuous).1
      (h0.mono fun x hx => sub_eq_zero.1 hx)

end PlanarDrift.Res
