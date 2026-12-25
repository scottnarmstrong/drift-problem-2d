module

public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Spaces.Test
public import PlanarDrift.Proofs.Flow.Square.Cells

/-! Tools for the energy estimate in frames (§7.1): cutoff functions between concentric
squares whose sides differ by two, Hölder norms in unit squares, and the sum over the cells of the
integrals over the squares of three times their side ("every point lies in at most nine of the
larger squares"). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarDrift.FlowSquare

/-- `b.cutoff` between the squares of sides `a` and `a + 2`, with one constant. -/
theorem exists_cutoff : ∃ B : ℝ, 1 ≤ B ∧ ∀ (z : Plane) (a : ℝ), 0 ≤ a → ∃ θ : Plane → ℝ,
    IsTest (openSquare z (a + 2)) θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ openSquare z a, θ x = 1) ∧
    (∀ x ∈ openSquare z a, ∇ θ x = 0) ∧ (∀ x, ‖∇ θ x‖ ≤ B) ∧
    (∀ x y, |θ x - θ y| ≤ B * ‖x - y‖) ∧ ∀ x y, ‖∇ θ x - ∇ θ y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨C, h⟩ := Bg.Cutoff.proof
  set B := max 1 (max (C 1) (C 2))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, fun z a ha => ?_⟩
  obtain ⟨θ, hθ, h01, h1, hd⟩ := h z a (a + 2) ha (by linarith)
  have h1' : ∀ x ∈ openSquare z a, θ x = 1 := fun x hx => h1 x fun i => (hx i).le
  have hC2 : ContDiff ℝ 2 θ := hθ.contDiff.of_le (by
    rw [show (2 : WithTop ℕ∞) = ((2 : ℕ∞) : WithTop ℕ∞) from rfl]
    exact WithTop.coe_le_coe.2 le_top)
  have d1 : ∀ x, ‖fderiv ℝ θ x‖ ≤ B := fun x => by
    have := hd 1 x
    rw [norm_iteratedFDeriv_one, add_sub_cancel_left, pow_one] at this
    have h2 : C 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have d2 : ∀ x, ‖fderiv ℝ (fderiv ℝ θ) x‖ ≤ B := fun x => by
    have := hd 2 x
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, add_sub_cancel_left] at this
    have h2 : C 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hg : ∀ x y, ‖∇ θ x - ∇ θ y‖ = ‖fderiv ℝ θ x - fderiv ℝ θ y‖ := fun x y => by
    simp only [gradient]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine ⟨θ, hθ, h01, h1', fun x hx => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · have : θ =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(Norms.isOpen_openSquare z a).mem_nhds hx] with y hy using h1' y hy
    simp [gradient, this.fderiv_eq]
  · simpa [gradient] using d1 x
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun x _ => hC2.differentiable (by norm_num) x) (fun x _ => d1 x) convex_univ
      (mem_univ y) (mem_univ x)
  · rw [hg]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun x _ => (hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ => d2 x) convex_univ (mem_univ y) (mem_univ x)

/-- In a unit square a Lipschitz bound gives a Hölder bound. -/
theorem lip_le_holder {z x y : Plane} (hx : x ∈ openSquare z 1) (hy : y ∈ openSquare z 1) :
    ‖x - y‖ ≤ 2 * ‖x - y‖ ^ (1 / 8 : ℝ) := by
  have h2 : ‖x - y‖ ≤ 2 := by
    have h0 : ∀ i, |(x - y) i| < 1 := fun i => by
      have h1 := abs_lt.1 (hx i)
      have h2 := abs_lt.1 (hy i)
      rw [abs_lt, PiLp.sub_apply]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 := pow_le_one₀ (n := 2) (abs_nonneg _) (h0 0).le
    have h2 := pow_le_one₀ (n := 2) (abs_nonneg _) (h0 1).le
    simp only [Real.norm_eq_abs]
    linarith
  rcases (norm_nonneg (x - y)).eq_or_lt with h | h
  · rw [← h]; positivity
  · have h3 : ‖x - y‖ = ‖x - y‖ ^ (7 / 8 : ℝ) * ‖x - y‖ ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add h]; norm_num
    have h4 : ‖x - y‖ ^ (7 / 8 : ℝ) ≤ 2 := by
      calc _ ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by gcongr
        _ ≤ 2 ^ (1 : ℝ) := by gcongr <;> norm_num
        _ = 2 := Real.rpow_one 2
    calc ‖x - y‖ = _ := h3
      _ ≤ _ := by gcongr

/-- The squares of side three around the cells of a partition cover each point at most nine times:
the integrated form. -/
theorem sum_setIntegral_triple_le {N : ℕ} (hN : 0 < N) (z : Plane) {g : Plane → ℝ}
    (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x) :
    ∑ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z N N k) 3, g x ≤ 9 * ∫ x, g x := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hc : ∀ (k : Fin 2 → Fin N) (j : Fin 2 → Fin 3),
      subCentre (subCentre z N N k) (3 : ℕ) 3 j =
        subCentre (WithLp.toLp 2 fun i => z i + ((j i : ℝ) - 1)) N N k := fun k j => by
    ext i
    simp only [subCentre, div_self hN']
    push_cast
    ring
  have h3 : ∀ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z N N k) 3, g x =
      ∑ j : Fin 2 → Fin 3, ∫ x in openSquare
        (subCentre (WithLp.toLp 2 fun i => z i + ((j i : ℝ) - 1)) N N k) 1, g x := fun k => by
    have := setIntegral_eq_sum_cells (z := subCentre z N N k) (N := 3) (by norm_num)
      hg.integrableOn
    simp only [hc] at this
    exact_mod_cast this
  calc _ = ∑ j : Fin 2 → Fin 3, ∑ k : Fin 2 → Fin N, ∫ x in openSquare
        (subCentre (WithLp.toLp 2 fun i => z i + ((j i : ℝ) - 1)) N N k) 1, g x := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => h3 k
    _ = ∑ j : Fin 2 → Fin 3,
        ∫ x in openSquare (WithLp.toLp 2 fun i => z i + ((j i : ℝ) - 1)) N, g x :=
        Finset.sum_congr rfl fun j _ => (setIntegral_eq_sum_cells hN hg.integrableOn).symm
    _ ≤ ∑ _j : Fin 2 → Fin 3, ∫ x, g x :=
        Finset.sum_le_sum fun j _ => setIntegral_le_integral hg (.of_forall h0)
    _ = _ := by simp

end PlanarDrift.FlowSquare

end
