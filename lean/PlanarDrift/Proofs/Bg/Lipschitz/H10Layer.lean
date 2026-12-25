module

public import PlanarDrift.Statements.Bg.Lipschitz
public import PlanarDrift.Proofs.Bg.SpacesNew.Increment
public import PlanarDrift.Proofs.Bg.Lipschitz.Charts
public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Target `Bg.LipH10Layer`, first part of node `b.lip.weighted` (§8.2). In a chart the
translation downwards by `A t` takes the layer out of the domain, so that the function is there its
own increment. -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift

theorem Bg.LipH10Layer.proof : Bg.LipH10Layer.Stmt := by
  intro U hU
  have hUm := hU.isOpen.measurableSet
  have hc := Lip.compl_nonempty hU.isBounded
  obtain ⟨R, hR, hUR⟩ := Spaces.exists_subset_openSquare hU.isBounded
  obtain ⟨P, hP, hPoin⟩ := Bg.Poincare.proof
  let α := {a : (Plane → ℝ) × (Plane → Plane) // IsH10 U a.1 a.2}
  have hQ : ∀ a : α, 0 ≤ ∫ x in U, ‖a.1.2 x‖ ^ 2 := fun a => integral_nonneg fun _ => sq_nonneg _
  have hex := Lip.exists_layer_bound (α := α) hU.isBounded
    (F := fun a x => a.1.1 x ^ 2) (N := fun a t => t ^ 2 * ∫ x in U, ‖a.1.2 x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun a => a.2.memLp.integrable_sq)
    (fun a t _ => mul_nonneg (sq_nonneg _) (hQ a))
  refine (hex ?_ ?_).elim fun C hC => ?_
  rotate_left 2
  · refine ⟨C, fun v p h t ht => ?_⟩
    rw [mul_assoc]
    exact hC ⟨(v, p), h⟩ t ht
  · intro x hx
    obtain ⟨e, l, A, H, hch⟩ := Lip.exists_isChart hU hx
    have hA : 0 < A := zero_lt_one.trans_le hch.one_le
    refine ⟨l / 4, by linarith [hch.pos], l / 4 / A, by have := hch.pos; positivity, A ^ 2, ?_⟩
    rintro ⟨⟨v, p⟩, h⟩ t ht htl
    have hAt : A * t ≤ l / 4 := by rw [lt_div_iff₀ hA] at htl; linarith
    have hE : MeasurableSet (Lip.layer U t ∩ ball x (l / 4)) :=
      ((Lip.isOpen_layer hU.isOpen t).inter isOpen_ball).measurableSet
    have hi := Bg.H10Increment.proof U hU.isOpen v p h ((A * t) • e)
    have hn : ‖(A * t) • e‖ ^ 2 = A ^ 2 * t ^ 2 := by
      rw [norm_smul, hch.norm_e, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hn] at hi
    have hvi : MemLp (U.indicator v) 2 volume := (memLp_indicator_iff_restrict hUm).2 h.memLp
    have hint := ((hvi.comp_measurePreserving
      (measurePreserving_sub_right volume ((A * t) • e))).sub hvi).integrable_sq
    calc ∫ y in Lip.layer U t ∩ ball x (l / 4), v y ^ 2
        = ∫ y in Lip.layer U t ∩ ball x (l / 4),
          (U.indicator v (y - (A * t) • e) - U.indicator v y) ^ 2 :=
          setIntegral_congr_fun hE fun y hy => by
            simp [hch.shift_notMem hc hy.2 ht hAt hy.1.2, hy.1.1]
      _ ≤ ∫ y, (U.indicator v (y - (A * t) • e) - U.indicator v y) ^ 2 :=
          setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact hi
  · intro τ hτ
    refine ⟨P * R ^ 2 / τ ^ 2, fun a t ht => ((hPoin 0 R hR a.1.1 a.1.2).1 U hU.isOpen hUR
      a.2).trans ?_⟩
    have h1 : 1 ≤ t ^ 2 / τ ^ 2 := by
      rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hτ.le ht 2
    have h2 : 0 ≤ P * R ^ 2 * ∫ x in U, ‖a.1.2 x‖ ^ 2 := mul_nonneg (by positivity) (hQ a)
    calc _ ≤ (P * R ^ 2 * ∫ x in U, ‖a.1.2 x‖ ^ 2) * (t ^ 2 / τ ^ 2) :=
          le_mul_of_one_le_right h2 h1
      _ = _ := by ring

end PlanarDrift
