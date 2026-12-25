module

public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Excess.Contraction.Tools

/-! Tools for the flux defect (Subsection 12.1, §§12–12.1): the algebra of the flux, integrability
of the products in a square, averages, affine functions, and the equation tested in `H¹₀`. -/

public section

open MeasureTheory Set Filter
open scoped Gradient RealInnerProductSpace ENNReal
open PlanarDrift.Contraction (average_mul average_smul avgEnergy_sq avgEnergy_nonneg flux_sub)

namespace PlanarDrift.FluxDefect

open Spaces

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ}

/-! ### The flux -/

theorem inner_flux (p : Plane → Plane) (x q : Plane) :
    ⟪flux ρ k p x, q⟫ = ρ x * ⟪p x, q⟫ - k x * ⟪rot (p x), q⟫ := by
  rw [flux, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

/-- `𝐚ξ · ζ = 𝐚ᵗζ · ξ`. -/
theorem inner_flux_comm (p q : Plane → Plane) (x : Plane) :
    ⟪flux ρ k p x, q x⟫ = ⟪flux ρ (-k) q x, p x⟫ := by
  rw [inner_flux, inner_flux, inner_rot_comm (p x) (q x), real_inner_comm (q x) (p x),
    Pi.neg_apply]
  ring

/-! ### Integrability in a square -/

section

variable {U : Set Plane}

theorem isCoeff_neg (h : IsCoeff U ρ k) : IsCoeff U ρ (-k) := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  exact ⟨h.aestronglyMeasurable_rho, h.aestronglyMeasurable_k.neg, M, hM,
    hb.mono fun x hx => by simpa using hx⟩

theorem isCoeff_mono {V : Set Plane} (hV : V ⊆ U) (h : IsCoeff U ρ k) : IsCoeff V ρ k := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  exact ⟨h.aestronglyMeasurable_rho.mono_set hV, h.aestronglyMeasurable_k.mono_set hV, M, hM,
    ae_restrict_of_ae_restrict_of_subset hV hb⟩

theorem ae_pos (h : IsCoeff U ρ k) : ∀ᵐ x ∂volume.restrict U, 0 < ρ x := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  exact hb.mono fun x hx => (inv_pos.2 hM).trans_le hx.1

theorem memLp_top_rho (h : IsCoeff U ρ k) : MemLp ρ ∞ (volume.restrict U) := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  refine memLp_top_of_bound h.aestronglyMeasurable_rho M (hb.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1, inv_pos.2 hM], hx.2.1⟩

theorem memLp_top_inv (h : IsCoeff U ρ k) : MemLp (fun x => (ρ x)⁻¹) ∞ (volume.restrict U) := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  refine memLp_top_of_bound h.aestronglyMeasurable_rho.aemeasurable.inv.aestronglyMeasurable M
    (hb.mono fun x hx => ?_)
  have h0 := inv_pos.2 hM
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (h0.trans_le hx.1))]
  exact inv_le_of_inv_le₀ hM hx.1

theorem memLp_top_k (h : IsCoeff U ρ k) : MemLp k ∞ (volume.restrict U) := by
  obtain ⟨M, -, hb⟩ := h.bounds
  exact memLp_top_of_bound h.aestronglyMeasurable_k M (hb.mono fun x hx => hx.2.2)

theorem memLp_flux (h : IsCoeff U ρ k) {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (flux ρ k p) 2 (volume.restrict U) :=
  ((memLp_top_rho h).smul (r := 2) hp).sub ((memLp_top_k h).smul (r := 2) (memLp_rot hp))

theorem integrable_rho_inner (h : IsCoeff U ρ k) {f g : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => ρ x * ⟪f x, g x⟫) (volume.restrict U) := by
  have := DirichletAux.integrable_inner ((memLp_top_rho h).smul (r := 2) hf) hg
  simpa only [Pi.smul_apply', real_inner_smul_left] using this

theorem integrable_rho_sq (h : IsCoeff U ρ k) {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict U)) :
    Integrable (fun x => ρ x * ‖f x‖ ^ 2) (volume.restrict U) := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_rho_inner h hf hf

end

/-! ### Averages -/

theorem int_sub {μ : Measure Plane} {E : Type*} [NormedAddCommGroup E] {f g : Plane → E}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

theorem avg_add {V : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Plane → E} (hf : Integrable f (volume.restrict V))
    (hg : Integrable g (volume.restrict V)) :
    ⨍ x in V, (f x + g x) = (⨍ x in V, f x) + ⨍ x in V, g x := by
  simp only [setAverage_eq]
  rw [integral_add hf hg, smul_add]

theorem avg_sub {V : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Plane → E} (hf : Integrable f (volume.restrict V))
    (hg : Integrable g (volume.restrict V)) :
    ⨍ x in V, (f x - g x) = (⨍ x in V, f x) - ⨍ x in V, g x := by
  simp only [setAverage_eq]
  rw [integral_sub hf hg, smul_sub]

theorem avg_inner {V : Set Plane} (q : Plane) {f : Plane → Plane}
    (hf : Integrable f (volume.restrict V)) : ⨍ x in V, ⟪q, f x⟫ = ⟪q, ⨍ x in V, f x⟫ := by
  simp only [setAverage_eq]
  rw [integral_inner hf, real_inner_smul_right, smul_eq_mul]

theorem avg_congr {V : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Plane → E} (h : f =ᵐ[volume.restrict V] g) : ⨍ x in V, f x = ⨍ x in V, g x := by
  simp only [setAverage_eq]
  rw [integral_congr_ae h]

theorem avg_const (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : ⨍ _x in openSquare z l, c = c :=
  setAverage_const (volume_openSquare_ne_zero z hl) (volume_openSquare_ne_top z l) c

/-- Fields in `L²` of a square are integrable. -/
theorem integrable_sq {f : Plane → Plane} (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    Integrable f (volume.restrict (openSquare z l)) :=
  haveI := isFiniteMeasure_openSquare z l
  hf.integrable one_le_two

theorem memLp_const_sq (c : Plane) :
    MemLp (fun _ => c) 2 (volume.restrict (openSquare z l)) :=
  haveI := isFiniteMeasure_openSquare z l
  memLp_const c

/-- The averages of `𝐚∇v + σ∇v` and `𝐚∇v - σ∇v`. -/
theorem avg_flux (hc : IsCoeff (openSquare z l) ρ k) (σ : ℝ) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) :
    (⨍ x in openSquare z l, (flux ρ k p x + σ • p x)) =
      (⨍ x in openSquare z l, flux ρ k p x) + σ • ⨍ x in openSquare z l, p x ∧
    (⨍ x in openSquare z l, (flux ρ k p x - σ • p x)) =
      (⨍ x in openSquare z l, flux ρ k p x) - σ • ⨍ x in openSquare z l, p x := by
  have a := integrable_sq (memLp_flux hc hp)
  have b : Integrable (fun x => σ • p x) (volume.restrict (openSquare z l)) :=
    (integrable_sq hp).smul σ
  rw [avg_add a b, avg_sub a b, average_smul]
  exact ⟨rfl, rfl⟩

/-- The Cauchy–Schwarz inequality for the energy, from the squares of `s ∇v - t ∇u`. -/
theorem avg_rho_inner_le {U : Set Plane} (h : IsCoeff U ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U)) :
    ⨍ x in U, ρ x * ⟪p x, q x⟫ ≤ avgEnergy U ρ p * avgEnergy U ρ q := by
  have key : ∀ s : ℝ, 0 ≤ (avgEnergy U ρ p ^ 2) * (s * s) +
      (2 * ⨍ x in U, ρ x * ⟪p x, q x⟫) * s + avgEnergy U ρ q ^ 2 := fun s => by
    have e : ∀ x, ρ x * ‖s • p x + q x‖ ^ 2 =
        (s * s) * (ρ x * ‖p x‖ ^ 2) + ((2 * s) * (ρ x * ⟪p x, q x⟫) + ρ x * ‖q x‖ ^ 2) :=
      fun x => by
        rw [norm_add_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
    have h0 := Contraction.average_nonneg (U := U) (f := fun x => ρ x * ‖s • p x + q x‖ ^ 2)
      ((ae_pos h).mono fun x hx => by positivity)
    simp only [e] at h0
    rw [avg_add ((integrable_rho_sq h hp).const_mul _)
      (((integrable_rho_inner h hp hq).const_mul _).fun_add (integrable_rho_sq h hq)),
      avg_add ((integrable_rho_inner h hp hq).const_mul _) (integrable_rho_sq h hq),
      average_mul, average_mul, ← avgEnergy_sq h, ← avgEnergy_sq h] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_
    (mul_nonneg (avgEnergy_nonneg _ _ _) (avgEnergy_nonneg _ _ _)))
  rw [mul_pow]
  linarith

/-! ### Affine functions -/

theorem gradient_inner_left (p : Plane) : ∇ (fun x : Plane => ⟪p, x⟫) = fun _ => p := by
  funext x
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ Plane p).hasFDerivAt

theorem isH1_affine (z : Plane) (l : ℝ) (p : Plane) :
    IsH1 (openSquare z l) (fun x => ⟪p, x⟫) fun _ => p := by
  have := isFiniteMeasure_openSquare z l
  have hc : ContDiff ℝ 1 fun x : Plane => ⟪p, x⟫ := contDiff_const.inner ℝ contDiff_id
  have h := Bg.H1OfContDiff.proof (openSquare z l) (isOpen_openSquare z l) _ hc.contDiffOn
  rw [gradient_inner_left] at h
  refine h ?_ (memLp_const p)
  obtain ⟨R, hR⟩ := (isBounded_openSquare z l).exists_norm_le
  refine MemLp.of_bound hc.continuous.aestronglyMeasurable (‖p‖ * R) ?_
  refine (ae_restrict_mem (isOpen_openSquare z l).measurableSet).mono fun x hx => ?_
  exact (norm_inner_le_norm p x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg p))

/-- The gradient of a function in `H¹₀` has average zero. -/
theorem avg_grad_H10 {φ : Plane → ℝ} {r : Plane → Plane} (h : IsH10 (openSquare z l) φ r) :
    ⨍ x in openSquare z l, r x = 0 := by
  rw [setAverage_eq, Bg.H10MeanGrad.proof _ (isOpen_openSquare z l) (isBounded_openSquare z l)
    _ _ h, smul_zero]

/-- The average of a field with values in `(∇H¹)^⊥` is zero. -/
theorem avg_orth {G : Plane → Plane} (h : IsOrthGradients (openSquare z l) G) :
    ⨍ x in openSquare z l, G x = 0 := by
  have key : ∀ q : Plane, ⟪q, ⨍ x in openSquare z l, G x⟫ = 0 := fun q => by
    rw [← avg_inner q (integrable_sq h.1), setAverage_eq]
    have := h.2 _ _ (isH1_affine z l q)
    simp only [real_inner_comm q] at this ⊢
    rw [this, smul_zero]
  exact inner_self_eq_zero.1 (key _)

/-! ### Solutions -/

/-- A solution of the homogeneous equation, tested in `H¹₀`. -/
theorem avg_flux_H10 (hW : Bg.WeakSolH10.Stmt) (hc : IsCoeff (openSquare z l) ρ k)
    {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hs : IsWeakSol (openSquare z l) ρ k 0 0 p) {w : Plane → ℝ} {r : Plane → Plane}
    (hw : IsH10 (openSquare z l) w r) :
    ⨍ x in openSquare z l, ⟪flux ρ k p x, r x⟫ = 0 := by
  have h := hW _ ρ k 0 p 0 (isOpen_openSquare z l) hc MemLp.zero MemLp.zero hp hs w r hw
  rw [setAverage_eq, h]
  simp

/-- The difference of two solutions is a solution. -/
theorem isWeakSol_sub {U : Set Plane} (hc : IsCoeff U ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (h : IsWeakSol U ρ k 0 0 p) (h' : IsWeakSol U ρ k 0 0 q) :
    IsWeakSol U ρ k 0 0 fun x => p x - q x := by
  intro φ hφ
  have a := h φ hφ
  have b := h' φ hφ
  simp only [flux_sub, inner_sub_left]
  rw [integral_sub (DirichletAux.integrable_inner (memLp_flux hc hp) (hφ.memLp_gradient 2 _))
    (DirichletAux.integrable_inner (memLp_flux hc hq) (hφ.memLp_gradient 2 _)), a, b]
  simp

end PlanarDrift.FluxDefect
