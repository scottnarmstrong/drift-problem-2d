module

public import PlanarDrift.Defs.Coarse
import PlanarDrift.Proofs.Bg.Spaces.Cutoff
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Caccioppoli's inequality for `-∇·(𝐚∇u) = ∇·g + q`, tested with `ζ² (u - c)`. Tool for
`Bg.InteriorHolder` and `Bg.DriftHolder` (§6.4, §9.2). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Hoelder

variable {V : Set Plane} {ρ k u q : Plane → ℝ} {p g : Plane → Plane} {lam : ℝ}

/-- `L²` convergence gives convergence of the integrals of scalar products. -/
theorem tendsto_integral_inner {μ : Measure Plane} {f : ℕ → Plane → Plane} {f₀ h : Plane → Plane}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hh : MemLp h 2 μ)
    (H : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪h x, f n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪h x, f₀ x⟫ ∂μ)) := by
  have key : ∀ (k : Plane → Plane) (hk : MemLp k 2 μ),
      ⟪hh.toLp h, hk.toLp k⟫ = ∫ x, ⟪h x, k x⟫ ∂μ := fun k hk => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 H
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hh.toLp h)) h1
  simpa only [key _ (hf _), key _ hf₀] using h2

theorem norm_flux_le (hlam : 0 < lam) {x : Plane}
    (h : lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) : ‖flux ρ k p x‖ ≤ 2 * lam⁻¹ * ‖p x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Spaces.norm_rot, Real.norm_of_nonneg (hlam.le.trans h.1),
    Real.norm_eq_abs]
  have a := mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg (p x))
  have b := mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg (p x))
  linarith

theorem memLp_flux (hlam : 0 < lam) (hc : IsCoeff V ρ k)
    (hb : ∀ᵐ x ∂volume.restrict V, lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹)
    (hp : MemLp p 2 (volume.restrict V)) : MemLp (flux ρ k p) 2 (volume.restrict V) := by
  refine hp.of_le_mul (c := 2 * lam⁻¹) ?_ (hb.mono fun x hx => norm_flux_le hlam hx)
  exact (hc.aestronglyMeasurable_rho.smul hp.aestronglyMeasurable).sub
    (hc.aestronglyMeasurable_k.smul (Spaces.memLp_rot hp).aestronglyMeasurable)

/-- The equation holds for test functions in `H¹₀`. -/
theorem weakSol_h10 (hF : MemLp (flux ρ k p) 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) (hq : MemLp q 2 (volume.restrict V))
    (h : IsWeakSol V ρ k g q p) {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 V w r) :
    ∫ x in V, ⟪flux ρ k p x, r x⟫ = (∫ x in V, q x * w x) - ∫ x in V, ⟪g x, r x⟫ := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have m n := (hφ n).memLp 2 (volume.restrict V)
  have m' n := (hφ n).memLp_gradient 2 (volume.restrict V)
  have t1 := tendsto_integral_inner m' hw.gradMemLp hF h2
  have t2 := tendsto_integral_inner m' hw.gradMemLp hg h2
  have t3 := Spaces.tendsto_integral_mul m hw.memLp hq h1
  have t4 : Tendsto (fun n => ∫ x in V, ⟪flux ρ k p x, ∇ (φ n) x⟫) atTop
      (𝓝 ((∫ x in V, w x * q x) - ∫ x in V, ⟪g x, r x⟫)) := by
    refine (t3.sub t2).congr fun n => ?_
    have i : Integrable (fun x => q x * φ n x) (volume.restrict V) := hq.integrable_mul (m n)
    rw [h (φ n) (hφ n), integral_sub i (DirichletAux.integrable_inner hg (m' n))]
    simp only [mul_comm (φ n _)]
  rw [tendsto_nhds_unique t1 t4]
  simp only [mul_comm (w _)]

/-- The function `ζ² (u - c)` and its gradient. -/
theorem isH10_test (hV : IsOpen V) [IsFiniteMeasure (volume.restrict V)] (hu : IsH1 V u p)
    {ζ : Plane → ℝ} (hζ : IsTest V ζ) (c : ℝ) :
    IsH10 V (fun x => ζ x ^ 2 * (u x - c))
      (fun x => ζ x ^ 2 • p x + (2 * ζ x * (u x - c)) • ∇ ζ x) := by
  have h2 := hζ.smooth_mul hζ.contDiff
  have h := (hu.sub (IsH1.const c)).mul_cutoff hV h2
  refine h.congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp only [Pi.sub_apply]; ring
  · have := Spaces.gradient_mul (hζ.differentiable x) (hζ.differentiable x)
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [this, ← add_smul, smul_smul]
    congr 2 <;> ring

theorem memLp_cut_smul (hu : IsH1 V u p) {ζ : Plane → ℝ} (hζ : IsTest V ζ)
    (h01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) : MemLp (fun x => ζ x • p x) 2 (volume.restrict V) := by
  refine hu.gradMemLp.of_le_mul (c := 1)
    (hζ.continuous.aestronglyMeasurable.smul hu.gradMemLp.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h01 x).1]
  exact mul_le_mul_of_nonneg_right (h01 x).2 (norm_nonneg _)

theorem memLp_smul_grad [IsFiniteMeasure (volume.restrict V)] (hu : IsH1 V u p) {ζ : Plane → ℝ}
    (hζ : IsTest V ζ) (c : ℝ) :
    MemLp (fun x => (u x - c) • ∇ ζ x) 2 (volume.restrict V) := by
  obtain ⟨M, hM⟩ := hζ.hasCompactSupport_gradient.exists_bound_of_continuous
    hζ.continuous_gradient
  refine (hu.memLp.sub (memLp_const c)).of_le_mul (c := M)
    ((hu.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
      hζ.continuous_gradient.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- The inequality between the integrands. -/
private theorem caccioppoli_aux {l m R a b d X Y G : ℝ} (hm1 : 1 ≤ m) (hlm : l * m = 1)
    (c4 : l * X ^ 2 ≤ R) (c1 : -a ≤ 2 * m * (X * Y)) (c2 : -b ≤ G * Y) (c3 : -d ≤ G * X) :
    X ^ 2 ≤ 34 * m ^ 4 * Y ^ 2 + 4 * m ^ 2 * G ^ 2 + 2 * m * (R + 2 * a + (d + 2 * b)) := by
  have hm0 : 0 < m := by linarith
  have c4' : 2 * X ^ 2 ≤ 2 * m * R := by
    calc _ = 2 * m * (l * X ^ 2) := by linear_combination (-2 * X ^ 2) * hlm
      _ ≤ _ := by gcongr
  have c1' := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 4 * m)
  have c2' := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 4 * m)
  have c3' := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 2 * m)
  have s1 := sq_nonneg (X - 8 * m ^ 2 * Y)
  have s2 := sq_nonneg (X - 2 * m * G)
  have s3 := sq_nonneg (m * G - Y)
  have s4 : 1 * Y ^ 2 ≤ m ^ 4 * Y ^ 2 :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ hm1) (sq_nonneg Y)
  ring_nf at *
  linarith

/-- Caccioppoli's inequality, with the source term as it is. -/
theorem caccioppoli (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hV : IsOpen V)
    [IsFiniteMeasure (volume.restrict V)] (hc : IsCoeff V ρ k)
    (hb : ∀ᵐ x ∂volume.restrict V, lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) (hu : IsH1 V u p)
    (hg : MemLp g 2 (volume.restrict V)) (hq : MemLp q 2 (volume.restrict V))
    (h : IsWeakSol V ρ k g q p) {ζ : Plane → ℝ} (hζ : IsTest V ζ) (h01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (c : ℝ) :
    ∫ x in V, ζ x ^ 2 * ‖p x‖ ^ 2 ≤ 34 * lam⁻¹ ^ 4 * (∫ x in V, (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2) +
      4 * lam⁻¹ ^ 2 * (∫ x in V, ‖g x‖ ^ 2) +
      2 * lam⁻¹ * ∫ x in V, q x * (ζ x ^ 2 * (u x - c)) := by
  have hw := isH10_test hV hu hζ c
  have hF := memLp_flux hlam hc hb hu.gradMemLp
  have e := weakSol_h10 hF hg hq h hw
  have mX := memLp_cut_smul hu hζ h01
  have mY := memLp_smul_grad hu hζ c
  have iX : Integrable (fun x => ζ x ^ 2 * ‖p x‖ ^ 2) (volume.restrict V) := by
    refine mX.norm.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have iY : Integrable (fun x => (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2) (volume.restrict V) := by
    refine mY.norm.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have iG : Integrable (fun x => ‖g x‖ ^ 2) (volume.restrict V) := hg.norm.integrable_sq
  have i1 := DirichletAux.integrable_inner hF hw.gradMemLp
  have i2 := DirichletAux.integrable_inner hg hw.gradMemLp
  set m := lam⁻¹ with hm
  have hm1 : 1 ≤ m := (one_le_inv₀ hlam).2 hlam1
  have hlm : lam * m = 1 := mul_inv_cancel₀ hlam.ne'
  have key : ∫ x in V, ζ x ^ 2 * ‖p x‖ ^ 2 ≤
      ∫ x in V, (34 * m ^ 4 * ((u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2) +
      4 * m ^ 2 * ‖g x‖ ^ 2 + 2 * m * (⟪flux ρ k p x, ζ x ^ 2 • p x +
        (2 * ζ x * (u x - c)) • ∇ ζ x⟫ + ⟪g x, ζ x ^ 2 • p x +
        (2 * ζ x * (u x - c)) • ∇ ζ x⟫)) := by
    refine integral_mono_ae iX (((iY.const_mul _).add (iG.const_mul _)).add
      ((i1.add i2).const_mul _)) ?_
    filter_upwards [hb] with x hx
    obtain ⟨h0, h1⟩ := h01 x
    have f1 := norm_flux_le (p := p) hlam hx
    have f2 := DirichletAux.inner_flux_self (ρ := ρ) (k := k) (p := p) x
    have b1 : |⟪flux ρ k p x, ∇ ζ x⟫| ≤ 2 * m * ‖p x‖ * ‖∇ ζ x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    have b2 := abs_real_inner_le_norm (g x) (p x)
    have b3 := abs_real_inner_le_norm (g x) (∇ ζ x)
    simp only [inner_add_right, real_inner_smul_right, f2]
    have c1 : -(⟪flux ρ k p x, ∇ ζ x⟫ * (ζ x * (u x - c))) ≤
        2 * m * ((ζ x * ‖p x‖) * (|u x - c| * ‖∇ ζ x‖)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      refine (mul_le_mul_of_nonneg_right b1 (by positivity)).trans (le_of_eq (by ring))
    have c2 : -(⟪g x, ∇ ζ x⟫ * (ζ x * (u x - c))) ≤ ‖g x‖ * (|u x - c| * ‖∇ ζ x‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      calc _ ≤ ‖g x‖ * ‖∇ ζ x‖ * (1 * |u x - c|) := by gcongr
        _ = _ := by ring
    have c3 : -(ζ x ^ 2 * ⟪g x, p x⟫) ≤ ‖g x‖ * (ζ x * ‖p x‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq]
      calc _ ≤ ζ x * 1 * (‖g x‖ * ‖p x‖) := by gcongr
        _ = _ := by ring
    have c4 : lam * (ζ x ^ 2 * ‖p x‖ ^ 2) ≤ ζ x ^ 2 * (ρ x * ‖p x‖ ^ 2) := by
      calc _ = ζ x ^ 2 * (lam * ‖p x‖ ^ 2) := by ring
        _ ≤ _ := by gcongr; exact hx.1
    have d1 : ζ x ^ 2 * ‖p x‖ ^ 2 = (ζ x * ‖p x‖) ^ 2 := by ring
    have d2 : (u x - c) ^ 2 * ‖∇ ζ x‖ ^ 2 = (|u x - c| * ‖∇ ζ x‖) ^ 2 := by rw [mul_pow, sq_abs]
    rw [d1] at c4 ⊢
    rw [d2]
    refine (caccioppoli_aux hm1 hlm c4 c1 c2 c3).trans (le_of_eq (by ring))
  refine key.trans (le_of_eq ?_)
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add i1 i2, e]
  · ring
  all_goals first
    | exact iY.const_mul _
    | exact iG.const_mul _
    | exact (iY.const_mul _).add (iG.const_mul _)
    | exact (i1.add i2).const_mul _

end PlanarDrift.Hoelder
