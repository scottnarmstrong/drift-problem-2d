module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
import PlanarDrift.Proofs.Elliptic.Dipole.Decay
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `BC.Dipole` (§7.9): the kernel `z_j ∂_i G(-z)` is `∫ e^{-t} z_i z_j / (2t) p_t(z) dt`,
with the heat kernel `p_t`. In the unit `√t` the inner function does not depend on `t`. So the
integral against a dilated periodic function with mean zero is at most `∫ C / (1 + r⁴t²) dt`, which
is `C r⁻²` for every `r > 0`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Dipole

open Kernels

/-- The kernel of the dipole. -/
@[expose] noncomputable def kernel (i j : Fin 2) (z : Plane) : ℝ := (∇ (yukawa 1) (-z)) i * z j

/-- The part of the kernel at the time `t`, without the factor `e^{-t}`. -/
private noncomputable def part (i j : Fin 2) (t : ℝ) (z : Plane) : ℝ :=
  (2 * t)⁻¹ * heat t z * (z i * z j)

private theorem uDecay_heat : UDecay 1 fun _ : Unit => heat 1 where
  contDiff _ := contDiff_heat 1
  bound n := by
    obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_heat_le n
    refine ⟨C * Real.exp 2, by positivity, fun _ x => (h 1 x one_pos).trans ?_⟩
    rw [Real.one_rpow, mul_one, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    nlinarith [sq_nonneg (‖x‖ - 4)]

private theorem pd_heat (j : Fin 2) (x : Plane) :
    pd j (heat 1) x = -(1 / 2) * (heat 1 x * x j) := by
  unfold pd
  rw [fderiv_heat_apply, EuclideanSpace.inner_single_right]
  simp
  ring

private theorem pd_pd_heat (i j : Fin 2) (x : Plane) : pd i (pd j (heat 1)) x =
    -(1 / 2) * (pd i (heat 1) x * x j + heat 1 x * if i = j then 1 else 0) := by
  have h1 := ((contDiff_heat 1).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Plane => y j) (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt
  rw [funext (pd_heat j)]
  unfold pd
  rw [((h1.fun_mul h2).const_mul (-(1 / 2 : ℝ))).fderiv]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

private theorem uDecay_part (i j : Fin 2) : UDecay 1 fun _ : Unit => part i j 1 := by
  have h := ((uDecay_heat.pd j).pd i |>.const_mul 2).add
    (uDecay_heat.const_mul (if i = j then 1 else 0))
  convert h using 2
  funext x
  rw [pd_pd_heat, pd_heat, part]
  ring

private theorem part_dilate (i j : Fin 2) {t : ℝ} (ht : 0 < t) (u : Plane) :
    part i j t (√t • u) = t⁻¹ * part i j 1 u := by
  have h := Real.sq_sqrt ht.le
  have e : heat t (√t • u) = t⁻¹ * heat 1 u := by
    unfold heat
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, h]
    have e1 : t * ‖u‖ ^ 2 / (4 * t) = ‖u‖ ^ 2 / (4 * 1) := by field_simp
    rw [e1, mul_inv (4 * Real.pi) t]
    ring
  simp only [part, e, PiLp.smul_apply, smul_eq_mul]
  have e2 : √t * u i * (√t * u j) = t * (u i * u j) := by linear_combination (u i * u j) * h
  rw [e2]
  field_simp

private theorem integrable_part (i j : Fin 2) {t : ℝ} (ht : 0 < t) : Integrable (part i j t) := by
  refine (integrable_comp_smul_iff volume (part i j t) (Real.sqrt_pos.2 ht).ne').1 ?_
  simp only [part_dilate i j ht]
  exact (integrable_of_decay (uDecay_part i j)).const_mul _

/-- The integral at the time `t` in the unit `√t`. -/
private theorem integral_part (i j : Fin 2) {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) (hg : ∀ a b, 0 < a →
    g (a * b) = a * g b) (F : Plane → ℝ) :
    ∫ z, F z * g (part i j t z) = ∫ u, F (√t • u) * g (part i j 1 u) := by
  have h := integral_dilate (fun z => F z * g (part i j t z)) 0 (Real.sqrt_pos.2 ht)
  simp only [zero_add, part_dilate i j ht, hg _ _ (inv_pos.2 ht), Real.sq_sqrt ht.le] at h
  have h2 : ∫ u, F (√t • u) * (t⁻¹ * g (part i j 1 u)) =
      t⁻¹ * ∫ u, F (√t • u) * g (part i j 1 u) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun u => by ring)
  rw [h2] at h
  exact (mul_left_cancel₀ (inv_pos.2 ht).ne' h).symm

private theorem measurable_part (i j : Fin 2) :
    Measurable fun p : ℝ × Plane => Real.exp (-p.1) * part i j p.1 p.2 := by
  unfold part
  have h := measurable_heat
  fun_prop

private theorem integrable_prod_part (i j : Fin 2) :
    Integrable (fun p : ℝ × Plane => Real.exp (-p.1) * part i j p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff (measurable_part i j).aestronglyMeasurable]
  constructor
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (integrable_part i j ht).const_mul (Real.exp (-t))
  · have h := (integrableOn_exp_neg_mul_Ioi one_pos).mul_const (∫ u, |part i j 1 u|)
    refine h.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have e := integral_part i j ht (|·|) (fun a b ha => by rw [abs_mul, abs_of_pos ha]) fun _ => 1
    simp only [one_mul] at e
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp, integral_const_mul, e, one_mul]

private theorem kernel_eq (i j : Fin 2) {z : Plane} (hz : z ≠ 0) :
    kernel i j z = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * part i j t z := by
  obtain ⟨h1, h2⟩ := gradient_yukawa one_pos (neg_ne_zero.2 hz)
  have h3 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm h1
  rw [← h2] at h3
  have h4 : (∇ (yukawa 1) (-z)) i = (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (∇ (yukawa 1) (-z)) :=
    rfl
  rw [kernel, h4, ← h3, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [gradient_heat, heat_neg, part, one_mul]
  simp
  ring

private theorem kernel_ae (i j : Fin 2) :
    (fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * part i j t z) =ᵐ[volume] kernel i j :=
  ae_ne_zero.mono fun _ hz => (kernel_eq i j hz).symm

theorem integrable_kernel (i j : Fin 2) : Integrable (kernel i j) :=
  (integrable_prod_part i j).integral_prod_right.congr (kernel_ae i j)

/-- `|z| |∇G(z)| ≤ C`. -/
theorem exists_kernel_le : ∃ C : ℝ, 0 < C ∧ ∀ i j, ∀ᵐ z, |kernel i j z| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_yukawa_le (n := 1) le_rfl
  refine ⟨C, hC, fun i j => ae_ne_zero.mono fun z hz => ?_⟩
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := h 1 (-z) one_pos (neg_ne_zero.2 hz)
  rw [← Basic.norm_gradient_eq_iteratedFDeriv, norm_neg, pow_one] at h1
  have h2 : ‖∇ (yukawa 1) (-z)‖ ≤ C / ‖z‖ :=
    h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simp; positivity)))
  have h3 := PiLp.norm_apply_le (∇ (yukawa 1) (-z)) i
  have h4 := PiLp.norm_apply_le z j
  rw [Real.norm_eq_abs] at h3 h4
  rw [kernel, abs_mul]
  calc _ ≤ C / ‖z‖ * ‖z‖ := by gcongr; exact h3.trans h2
    _ = C := div_mul_cancel₀ _ h0.ne'

/-- The kernel against a dilated periodic function with mean zero, for every `r > 0`. -/
theorem exists_kernel_periodic_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin 2) (f : Plane → ℝ),
    Measurable f → (∀ x, |f x| ≤ 1) → (∀ x (n : Fin 2 → ℤ), f (x + latticePoint n) = f x) →
    ∫ x in unitCell, f x = 0 → ∀ (y : Plane) (r : ℝ), 0 < r →
      |∫ z, kernel i j z * f (y + r • z)| ≤ C * (r ^ 2)⁻¹ := by
  choose C hC0 hC using fun q : Fin 2 × Fin 2 => exists_dilate_le (uDecay_part q.1 q.2)
  have hS (i j : Fin 2) : C (i, j) ≤ ∑ q, C q :=
    Finset.single_le_sum (fun q _ => hC0 q) (Finset.mem_univ (i, j))
  have hS0 : 0 ≤ ∑ q, C q := Finset.sum_nonneg fun q _ => hC0 q
  refine ⟨(∑ q, C q) * (Real.pi / 2), by positivity, fun i j f hf hf1 hfp hf0 y r hr => ?_⟩
  set S := ∑ q, C q
  have hr2 : 0 < r ^ 2 := by positivity
  have hfm : Measurable fun z : Plane => f (y + r • z) := hf.comp (by fun_prop)
  have i1 : Integrable (fun p : ℝ × Plane => Real.exp (-p.1) * part i j p.1 p.2 * f (y + r • p.2))
      ((volume.restrict (Ioi 0)).prod volume) :=
    (integrable_prod_part i j).mul_bdd (c := 1) (hfm.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => hf1 _)
  have e1 : ∫ z, kernel i j z * f (y + r • z) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ∫ u, f (y + (r * √t) • u) * part i j 1 u := by
    have h0 : ∫ z, kernel i j z * f (y + r • z) =
        ∫ z, ∫ t in Ioi (0 : ℝ), Real.exp (-t) * part i j t z * f (y + r • z) := by
      refine integral_congr_ae ((kernel_ae i j).mono fun z hz => ?_)
      simp only [integral_mul_const, hz]
    rw [h0]
    rw [← integral_integral_swap (f := fun t z => Real.exp (-t) * part i j t z * f (y + r • z)) i1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h := integral_part i j ht id (fun _ _ _ => rfl) fun z => f (y + r • z)
    simp only [id, smul_smul] at h
    simp only [← h, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have a1 : IntegrableOn (fun t : ℝ => (1 + (r ^ 2 * t) ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.comp_mul_left' hr2.ne').integrableOn
  have a2 : ∫ t in Ioi (0 : ℝ), (1 + (r ^ 2 * t) ^ 2)⁻¹ = (r ^ 2)⁻¹ * (Real.pi / 2) := by
    have h := integral_comp_mul_left_Ioi (fun t : ℝ => (1 + t ^ 2)⁻¹) 0 hr2
    rw [h, mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (a1.const_mul S)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)).trans
    (le_of_eq (by rw [integral_const_mul, a2]; ring))
  have ht' : 0 < t := ht
  have b := hC (i, j) f hf hf1 hfp hf0 y (r * √t) (mul_pos hr (Real.sqrt_pos.2 ht'))
  have e2 : (r * √t) ^ 4 = (r ^ 2 * t) ^ 2 := by
    rw [mul_pow, show √t ^ 4 = (√t ^ 2) ^ 2 by ring, Real.sq_sqrt ht'.le]; ring
  rw [e2] at b
  rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
  calc _ ≤ 1 * (S * (1 + (r ^ 2 * t) ^ 2)⁻¹) := by
        gcongr
        · exact Real.exp_le_one_iff.2 (by linarith)
        · exact b.trans (by gcongr; exact hS i j)
    _ = _ := one_mul _

end PlanarDrift.Dipole
