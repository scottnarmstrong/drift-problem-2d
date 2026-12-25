module

public import PlanarDrift.Proofs.Bg.Dirichlet.LaxMilgram
public import PlanarDrift.Proofs.Good.Exit.MaxPrinciple
public import PlanarDrift.Statements.Good.Background
public import PlanarDrift.Proofs.Bg.Basic.Disk

/-! Target `Good.SupDrift` (`b.sup.drift`, for §4.6): the solution of `-σΔu + β·∇u = f` with zero
boundary values is bounded by the norm of `f` in `L²`, uniformly for `|β| ≤ B`. First the equation
with a large mass, by truncation and Sobolev's inequality of `W^{1,1}`; then a barrier for the
difference, by the maximum principle. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

/-- The bound from above of the solution of the equation with a large mass. -/
theorem sup_le_of_mass {Cs : ℝ} (hCs : 0 < Cs) {U : Set Plane} (hU : IsOpen U)
    [IsFiniteMeasure (volume.restrict U)]
    (hSob : ∀ (T : Plane → ℝ) (s : Plane → Plane), IsH10 U T s →
      √(∫ x in U, T x ^ 2) ≤ Cs * ∫ x in U, ‖s x‖)
    {σ K Lam : ℝ} (hσ : 1 / 2 ≤ σ) (hLam : K ^ 2 ≤ Lam) {β : Plane → Plane}
    (hβm : AEStronglyMeasurable β (volume.restrict U))
    (hβ : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ K) {f v : Plane → ℝ} {p : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict U)) (hv : IsH10 U v p)
    (heq : ∀ w s, IsH10 U w s →
      ∫ x in U, (⟪σ • p x, s x⟫ + (⟪β x, p x⟫ + Lam * v x) * w x) = ∫ x in U, f x * w x) :
    ∀ᵐ x ∂volume.restrict U,
      v x ≤ 16 * Cs ^ 2 * √((volume.restrict U).real univ) * √(∫ x in U, f x ^ 2) := by
  set μ := volume.restrict U with hμ
  set N := √(∫ x, f x ^ 2 ∂μ) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hvm : AEMeasurable v μ := hv.memLp.aestronglyMeasurable.aemeasurable
  have hA : ∀ m : ℝ, NullMeasurableSet {x | m < v x} μ := fun m =>
    nullMeasurableSet_lt aemeasurable_const hvm
  have hp := hv.posPart hU
  have mβ : MemLp (fun x => ⟪β x, p x⟫ + Lam * v x) 2 μ := by
    refine MemLp.add ((hv.gradMemLp.norm.const_mul K).mono'
      (hβm.inner hv.gradMemLp.aestronglyMeasurable) (hβ.mono fun x hx => ?_)) (hv.memLp.const_mul _)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  -- the truncation
  have step : ∀ m m' : ℝ, 0 ≤ m → m < m' →
      (m' - m) * √(μ.real {x | m' < v x}) ≤ 4 * N * Cs ^ 2 * √(μ.real {x | m < v x}) ^ 2 := by
    intro m m' hm hmm
    have hT := isH10_truncate hU hp (fun x => le_max_right _ _) hm
    set T : Plane → ℝ := fun x => max (max (v x) 0 - m) 0 with hTdef
    set s := {x | m < max (v x) 0}.indicator ({x | 0 < v x}.indicator p) with hs
    have hT1 : ∀ x, m < v x → T x = v x - m ∧ s x = p x := fun x hx => by
      have h1 : 0 < v x := hm.trans_lt hx
      have h2 : max (v x) 0 = v x := max_eq_left h1.le
      refine ⟨?_, ?_⟩
      · simp only [hTdef, h2]
        exact max_eq_left (by linarith)
      · rw [hs, indicator_of_mem (by simpa only [mem_ofPred_eq, h2] using hx),
          indicator_of_mem (by exact h1)]
    have hT0 : ∀ x, ¬m < v x → T x = 0 ∧ s x = 0 := fun x hx => by
      have h1 : max (v x) 0 ≤ m := max_le (not_lt.1 hx) hm
      refine ⟨max_eq_right (by linarith), ?_⟩
      rw [hs, indicator_of_notMem (by simpa only [mem_ofPred_eq, not_lt] using h1)]
    have key := heq _ _ hT
    have i1 : Integrable (fun x => ‖s x‖ ^ 2) μ := hT.gradMemLp.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun x => ⟪σ • p x, s x⟫ + (⟪β x, p x⟫ + Lam * v x) * T x) μ :=
      (integrable_inner (hv.gradMemLp.const_smul σ) hT.gradMemLp).add (mβ.integrable_mul hT.memLp)
    have hpt : ∀ᵐ x ∂μ, 1 / 4 * ‖s x‖ ^ 2 ≤
        ⟪σ • p x, s x⟫ + (⟪β x, p x⟫ + Lam * v x) * T x := by
      filter_upwards [hβ] with x hx
      by_cases h : m < v x
      · obtain ⟨e1, e2⟩ := hT1 x h
        have hT' : 0 ≤ T x := le_max_right _ _
        have h1 : |⟪β x, p x⟫| ≤ K * ‖p x‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right (abs_le.1 h1).1 hT'
        have h3 : Lam * T x * T x ≤ Lam * v x * T x := by
          have : 0 ≤ Lam := (sq_nonneg K).trans hLam
          have : T x ≤ v x := by linarith
          gcongr
        have h4 : K ^ 2 * (T x * T x) ≤ Lam * (T x * T x) :=
          mul_le_mul_of_nonneg_right hLam (mul_self_nonneg _)
        have h5 : 1 / 2 * ‖p x‖ ^ 2 ≤ σ * ‖p x‖ ^ 2 := by gcongr
        rw [e2, real_inner_smul_left, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg (‖p x‖ / 2 - K * T x)]
      · obtain ⟨e1, e2⟩ := hT0 x h
        rw [e1, e2]
        simp
    have h1 := integral_mono_ae (i1.const_mul _) i2 hpt
    rw [key, integral_const_mul] at h1
    have h2 := integral_mul_le_sqrt hf hT.memLp
    have h3 := hSob _ _ hT
    have h4 := integral_norm_le_sqrt hT.gradMemLp (hA m) fun x hx => (hT0 x hx).2
    set X := √(∫ x, ‖s x‖ ^ 2 ∂μ) with hX
    set a := √(μ.real {x | m < v x})
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hX2 : X ^ 2 = ∫ x, ‖s x‖ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
    have h5 : √(∫ x, T x ^ 2 ∂μ) ≤ Cs * (X * a) := h3.trans (mul_le_mul_of_nonneg_left h4 hCs.le)
    have h6 : 1 / 4 * X ^ 2 ≤ N * (Cs * (X * a)) := by
      rw [hX2]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h5 hN0))
    have h7 : X ≤ 4 * N * Cs * a := by
      rcases hX0.eq_or_lt with h | h
      · rw [← h]; positivity
      · refine le_of_mul_le_mul_left ?_ h
        nlinarith
    have h8 : (m' - m) * √(μ.real {x | m' < v x}) ≤ √(∫ x, T x ^ 2 ∂μ) := by
      have hmm0 : 0 ≤ m' - m := by linarith
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator₀ (hA m')]
      refine integral_mono ((integrable_const _).indicator₀ (hA m')) hT.memLp.integrable_sq
        fun x => ?_
      by_cases h : m' < v x
      · rw [indicator_of_mem (by exact h), (hT1 x (hmm.trans h)).1]
        exact pow_le_pow_left₀ hmm0 (by linarith) 2
      · rw [indicator_of_notMem (by exact h)]
        exact sq_nonneg _
    calc (m' - m) * √(μ.real {x | m' < v x}) ≤ Cs * (X * a) := h8.trans h5
      _ ≤ Cs * (4 * N * Cs * a * a) := by gcongr
      _ = 4 * N * Cs ^ 2 * a ^ 2 := by ring
  -- the iteration
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, v x ≤ 16 * Cs ^ 2 * √(μ.real univ) * N + 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 := stampacchia (y := fun m => √(μ.real {x | m < v x})) (L := 4 * N * Cs ^ 2)
      (Y := √(μ.real univ)) (M := 16 * Cs ^ 2 * √(μ.real univ) * N + 1 / ((n : ℝ) + 1))
      (fun m => Real.sqrt_nonneg _) (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (measureReal_mono (subset_univ _))) step
      (fun m m' h => Real.sqrt_le_sqrt (measureReal_mono fun x hx => lt_of_le_of_lt h hx))
      (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
        linarith)
    have h2 := le_antisymm (Real.sqrt_eq_zero'.1 h1) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at h2
    rw [ae_iff]
    simpa only [not_le] using h2
  filter_upwards [ae_all_iff.2 hall] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).trans (by linarith)

/-- The barrier `A (e^{2μD} - e^{μ(x₀+D)})`: its gradient, and the integral of the gradient against
a test function. -/
theorem exists_barrier {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) (A μ D : ℝ) :
    ∃ g : Plane → Plane,
      (∀ x, g x = (-(A * μ * Real.exp (μ * (x 0 + D)))) • EuclideanSpace.single 0 (1 : ℝ)) ∧
      IsH1 U (fun x => A * (Real.exp (2 * μ * D) - Real.exp (μ * (x 0 + D)))) g ∧
      ∀ φ, IsTest U φ → ∫ x in U, ⟪g x, ∇ φ x⟫ =
        ∫ x in U, A * μ ^ 2 * Real.exp (μ * (x 0 + D)) * φ x := by
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hbd : ∀ {E : Type} [NormedAddCommGroup E] (F : Plane → E), Continuous F →
      MemLp F 2 (volume.restrict U) := fun F hF => by
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
    have h1 : AEStronglyMeasurable F (volume.restrict U) :=
      hF.continuousOn.aestronglyMeasurable hU.measurableSet
    exact MemLp.of_bound h1 C ((ae_restrict_mem hU.measurableSet).mono fun x hx =>
      hC x (subset_closure hx))
  have hE : ∀ c x, HasFDerivAt (fun x : Plane => c * Real.exp (μ * (x 0 + D)))
      ((c * μ * Real.exp (μ * (x 0 + D))) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
    intro c x
    have h1 : HasFDerivAt (fun x : Plane => x 0) (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt
    refine (((h1.add_const D).const_mul μ).exp.const_mul c).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hG : ∀ (F : Plane → ℝ) (a : Plane → ℝ), (∀ x, HasFDerivAt F
      (a x • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x) → Continuous a →
      IsH1 U F (fun x => a x • EuclideanSpace.single 0 (1 : ℝ)) := by
    intro F a hF ha
    have e : ∇ F = fun x => a x • EuclideanSpace.single 0 (1 : ℝ) := by
      funext x
      ext i
      rw [gradient_apply, (hF x).fderiv]
      fin_cases i <;> simp
    have hc : ContDiff ℝ 1 F := by
      refine contDiff_one_iff_fderiv.2 ⟨fun x => (hF x).differentiableAt, ?_⟩
      rw [show fderiv ℝ F = fun x => a x • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) from
        funext fun x => (hF x).fderiv]
      exact ha.smul continuous_const
    rw [← e]
    refine Bg.H1OfContDiff.proof U hU F hc.contDiffOn (hbd _ hc.continuous) (hbd _ ?_)
    rw [e]
    exact ha.smul continuous_const
  refine ⟨_, fun x => rfl, hG _ _ (fun x => ?_) (by fun_prop), fun φ hφ => ?_⟩
  · have h1 := ((hE A x).neg.const_add (A * Real.exp (2 * μ * D)))
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · rw [neg_smul]
    · simp only [Pi.neg_apply]
      ring
  · have h1 := (hG _ _ (fun x => hE (A * μ) x) (by fun_prop)).weakGrad φ hφ 0
    have e1 : ∀ x : Plane, ⟪(-(A * μ * Real.exp (μ * (x 0 + D)))) • EuclideanSpace.single 0 (1 : ℝ),
        ∇ φ x⟫ = -(A * μ * Real.exp (μ * (x 0 + D)) *
          fderiv ℝ φ x (EuclideanSpace.single 0 1)) := fun x => by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, gradient_apply]
      simp
    simp only [e1]
    rw [integral_neg, h1, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul]
    ring

/-- The bound from above for a right side which is bounded by `V`. -/
theorem sup_le_of_bounded {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {D : ℝ}
    (hD : ∀ x ∈ U, |x 0| ≤ D) {σ K V : ℝ} (hσ : 1 / 2 ≤ σ) (hK : 0 ≤ K) (hV : 0 ≤ V)
    {β : Plane → Plane} (hβm : AEStronglyMeasurable β (volume.restrict U))
    (hβ : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ K) {q z : Plane → ℝ} {p : Plane → Plane}
    (hq : MemLp q 2 (volume.restrict U)) (hqV : ∀ᵐ x ∂volume.restrict U, q x ≤ V)
    (hz : IsH10 U z p)
    (heq : ∀ φ, IsTest U φ → ∫ x in U, (⟪σ • p x, ∇ φ x⟫ + ⟪β x, p x⟫ * φ x) =
      ∫ x in U, q x * φ x) :
    ∀ᵐ x ∂volume.restrict U, z x ≤ V * Real.exp (2 * (2 * K + 2) * D) := by
  have hσ0 : 0 < σ := by linarith
  set m := 2 * K + 2 with hm
  obtain ⟨g, hg, hh, hgt⟩ := exists_barrier hU hb V m D
  set h : Plane → ℝ := fun x => V * (Real.exp (2 * m * D) - Real.exp (m * (x 0 + D))) with hdef
  have hx0 : ∀ x ∈ U, 0 ≤ h x ∧ 1 ≤ Real.exp (m * (x 0 + D)) := fun x hx => by
    have h1 := abs_le.1 (hD x hx)
    have hm0 : 0 ≤ m := by positivity
    refine ⟨mul_nonneg hV (sub_nonneg.2 (Real.exp_le_exp.2 ?_)), Real.one_le_exp ?_⟩
    · nlinarith
    · exact mul_nonneg hm0 (by linarith)
  have hP : IsH1 U (fun x => h x - z x) (fun x => g x - p x) := hh.sub hz.toIsH1
  have mβ : ∀ {P : Plane → Plane}, MemLp P 2 (volume.restrict U) →
      MemLp (fun x => ⟪β x, P x⟫) 2 (volume.restrict U) := fun {P} hP =>
    (hP.norm.const_mul K).mono' (hβm.inner hP.aestronglyMeasurable) (hβ.mono fun x hx =>
      (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hU' := ae_restrict_mem (μ := volume) hU.measurableSet
  have key := nonneg_of_drift hU hb (K := 2 * K) (by positivity) hP
    ((mβ hP.gradMemLp).const_mul σ⁻¹) (fun φ hφ hφ0 => ?_) ?_ ?_
  · filter_upwards [key, hU'] with x hx hxU
    have h1 : h x ≤ V * Real.exp (2 * m * D) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (m * (x 0 + D))]) hV
    linarith
  · -- the equation of `h - z`
    have i1 : Integrable (fun x => ⟪g x, ∇ φ x⟫) (volume.restrict U) :=
      integrable_inner hh.gradMemLp (hφ.memLp_gradient 2 _)
    have i2 : Integrable (fun x => ⟪β x, g x⟫ * φ x) (volume.restrict U) :=
      (mβ hh.gradMemLp).integrable_mul (hφ.memLp 2 _)
    have i3 : Integrable (fun x => ⟪σ • p x, ∇ φ x⟫ + ⟪β x, p x⟫ * φ x) (volume.restrict U) :=
      (integrable_inner (hz.gradMemLp.const_smul σ) (hφ.memLp_gradient 2 _)).add
        ((mβ hz.gradMemLp).integrable_mul (hφ.memLp 2 _))
    have i4 : Integrable (fun x => q x * φ x) (volume.restrict U) :=
      hq.integrable_mul (hφ.memLp 2 _)
    obtain ⟨C, hC⟩ := hφ.compact.exists_bound_of_continuous hφ.continuous
    have i5 : Integrable (fun x => V * m ^ 2 * Real.exp (m * (x 0 + D)) * φ x)
        (volume.restrict U) :=
      (Continuous.integrable_of_hasCompactSupport
        (by have := hφ.continuous; fun_prop) hφ.compact.mul_left).integrableOn
    have i6 : Integrable (fun x => σ * ⟪g x, ∇ φ x⟫ + ⟪β x, g x⟫ * φ x) (volume.restrict U) :=
      (i1.const_mul σ).add i2
    have i7 : Integrable (fun x => σ * (V * m ^ 2 * Real.exp (m * (x 0 + D)) * φ x) +
        ⟪β x, g x⟫ * φ x) (volume.restrict U) := (i5.const_mul σ).add i2
    have e1 : σ * ∫ x in U, (⟪g x - p x, ∇ φ x⟫ + σ⁻¹ * ⟪β x, g x - p x⟫ * φ x) =
        (∫ x in U, (σ * (V * m ^ 2 * Real.exp (m * (x 0 + D)) * φ x) + ⟪β x, g x⟫ * φ x)) -
          ∫ x in U, q x * φ x := by
      rw [integral_add (i5.const_mul σ) i2, integral_const_mul, ← hgt φ hφ, ← heq φ hφ,
        ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul σ) i2,
        ← integral_sub i6 i3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
      field_simp
      ring
    refine nonneg_of_mul_nonneg_right (a := σ) ?_ hσ0
    rw [e1, ← integral_sub i7 i4]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hβ, hqV, hU'] with x h1 h2 hxU
    obtain ⟨-, h3⟩ := hx0 x hxU
    set E := Real.exp (m * (x 0 + D)) with hE
    have h4 : |⟪β x, g x⟫| ≤ K * (V * m * E) := by
      have hn : ‖g x‖ = V * m * E := by
        rw [hg, norm_smul, PiLp.norm_single, norm_neg, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
      rw [← hn]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h5 : V ≤ σ * (V * m ^ 2 * E) + ⟪β x, g x⟫ := by
      have a1 := (abs_le.1 h4).1
      have a2 : 1 / 2 * (V * m ^ 2 * E) ≤ σ * (V * m ^ 2 * E) := by gcongr
      have a3 : 1 / 2 * (V * m ^ 2 * E) - K * (V * m * E) = V * E * (2 * K + 2) := by
        rw [hm]
        ring
      have a4 : V * 1 ≤ V * E := by gcongr
      have a5 : 0 ≤ V * E * K := by positivity
      nlinarith
    have h6 := mul_nonneg (sub_nonneg.2 (h2.trans h5)) (hφ0 x)
    simp only [Pi.zero_apply]
    linarith
  · filter_upwards [hβ] with x hx _
    have h1 : ⟪β x, g x - p x⟫ ≤ K * ‖g x - p x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have h2 : σ⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hσ0 two_pos]
      linarith
    have h3 : σ⁻¹ * ⟪β x, g x - p x⟫ ≤ σ⁻¹ * (K * ‖g x - p x‖) :=
      mul_le_mul_of_nonneg_left h1 (inv_pos.2 hσ0).le
    have h4 : σ⁻¹ * (K * ‖g x - p x‖) ≤ 2 * (K * ‖g x - p x‖) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  · refine ⟨_, Bg.H10Sandwich.proof U hU _ _ _ _ (hP.neg.posPart hU) (hz.posPart hU) ?_⟩
    filter_upwards [hU'] with x hx
    refine ⟨le_max_right _ _, max_le_max ?_ le_rfl⟩
    have := (hx0 x hx).1
    linarith

end GoodExit

open GoodExit Spaces DirichletAux in
/-- `b.sup.drift`, for §4.6. -/
theorem Good.SupDrift.proof : Good.SupDrift.Stmt := by
  intro U hU hb B
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨Cs, hCs, hSob⟩ := exists_sobolev
  obtain ⟨l, hl, hUl⟩ := exists_subset_openSquare hb
  have hD : ∀ x ∈ U, |x 0| ≤ l := fun x hx => by
    have h1 := (hUl hx) 0
    simp only [PiLp.zero_apply, sub_zero] at h1
    linarith
  set K := |B| with hK
  have hK0 : 0 ≤ K := abs_nonneg B
  set Lam := K ^ 2 with hLam
  set c₁ := 16 * Cs ^ 2 * √((volume.restrict U).real univ) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨c₁ + Lam * c₁ * Real.exp (2 * (2 * K + 2) * l), ?_⟩
  intro σ hσ β hβm hβB f u hf hsol
  have hβ : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ K := hβB.mono fun x hx => hx.trans (le_abs_self B)
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set N := √(∫ x in U, f x ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNe : eLpNorm f 2 (volume.restrict U) = ENNReal.ofReal N := by
    have h1 := sqrt_integral_sq_eq hf
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [hN, h1, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  have mβ : ∀ {P : Plane → Plane}, MemLp P 2 (volume.restrict U) →
      MemLp (fun x => ⟪β x, P x⟫) 2 (volume.restrict U) := fun {P} hP =>
    (hP.norm.const_mul K).mono' (hβm.inner hP.aestronglyMeasurable) (hβ.mono fun x hx =>
      (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  -- the solution as a function in `H¹₀`
  obtain ⟨p', q, hu', hq, heq'⟩ := hsol
  have hu : IsH10 U u q := by simpa only [Pi.zero_apply, sub_zero] using hq
  have hpq := hu'.grad_unique hU hu.toIsH1
  have heq : ∀ φ, IsTest U φ → ∫ x in U, (⟪σ • q x, ∇ φ x⟫ + ⟪β x, q x⟫ * φ x) =
      ∫ x in U, f x * φ x := by
    intro φ hφ
    have j1 : Integrable (fun x => σ * ⟪p' x, ∇ φ x⟫) (volume.restrict U) :=
      (integrable_inner hu'.gradMemLp (hφ.memLp_gradient 2 _)).const_mul σ
    have j2 : Integrable (fun x => ⟪β x, p' x⟫ * φ x) (volume.restrict U) :=
      (mβ hu'.gradMemLp).integrable_mul (hφ.memLp 2 _)
    rw [← heq' φ hφ, ← integral_const_mul, ← integral_add j1 j2]
    refine integral_congr_ae (hpq.mono fun x hx => ?_)
    simp only [hx, real_inner_smul_left]
  -- the solution with the mass
  have hcoeff : IsCoeff U (fun _ => σ) 0 := by
    refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 2, two_pos,
      Eventually.of_forall fun x => ⟨?_, hσ.2, by simp⟩⟩
    have := hσ.1
    norm_num at this ⊢
    exact this
  have hflux : ∀ (P : Plane → Plane) x, flux (fun _ => σ) 0 P x = σ • P x := fun P x => by
    simp [flux]
  obtain ⟨v, pv, hv, hveq, -⟩ := Bg.LaxMilgram.proof U (fun _ => σ) 0 (fun _ => Lam) 0 β (1 / 4) hU
    hb hcoeff (memLp_const _) MemLp.zero (memLp_top_of_bound hβm K hβ) (by norm_num)
    (fun φ hφ => by
      have i1 : Integrable (fun x => ‖∇ φ x‖ ^ 2) (volume.restrict U) :=
        (hφ.memLp_gradient 2 _).integrable_norm_pow two_ne_zero
      have i2 : Integrable (fun x => φ x * ⟪β x, ∇ φ x⟫) (volume.restrict U) :=
        (hφ.memLp 2 _).integrable_mul (mβ (hφ.memLp_gradient 2 _))
      have i3 : Integrable (fun x => φ x ^ 2) (volume.restrict U) := (hφ.memLp 2 _).integrable_sq
      rw [← integral_const_mul]
      refine integral_mono_ae (i1.const_mul _) (((i1.const_mul σ).add (by
        simpa only [Pi.zero_apply, zero_add] using i2)).add (i3.const_mul Lam))
        (hβ.mono fun x hx => ?_)
      have h1 : |φ x * ⟪β x, ∇ φ x⟫| ≤ |φ x| * (K * ‖∇ φ x‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (abs_nonneg _)
      have h2 : 1 / 2 * ‖∇ φ x‖ ^ 2 ≤ σ * ‖∇ φ x‖ ^ 2 := by gcongr; exact hσ.1
      have h3 : φ x ^ 2 = |φ x| ^ 2 := (sq_abs _).symm
      simp only [Pi.zero_apply, zero_add, hLam]
      rw [h3]
      nlinarith [sq_nonneg (‖∇ φ x‖ / 2 - K * |φ x|), (abs_le.1 h1).1])
    f 0 hf MemLp.zero
  have hveq' : ∀ w s, IsH10 U w s →
      ∫ x in U, (⟪σ • pv x, s x⟫ + (⟪β x, pv x⟫ + Lam * v x) * w x) = ∫ x in U, f x * w x := by
    intro w s hw
    simpa only [hflux, Pi.zero_apply, smul_zero, add_zero, inner_zero_left, sub_zero] using
      hveq w s hw
  -- the bound of `v`
  have hv1 := sup_le_of_mass hCs hU (fun T s hT => hSob U T s hU hfin hT) hσ.1 (le_refl (K ^ 2))
    hβm hβ hf hv hveq'
  have hv2 := sup_le_of_mass hCs hU (fun T s hT => hSob U T s hU hfin hT) hσ.1 (le_refl (K ^ 2))
    hβm hβ hf.neg hv.neg (fun w s hw => by
      have h1 := hveq' w s hw
      simp only [Pi.neg_apply, neg_mul, integral_neg, ← h1]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_neg, inner_neg_left, inner_neg_right]
      ring)
  simp only [Pi.neg_apply, neg_sq] at hv2
  -- the difference
  have hz : IsH10 U (fun x => u x - v x) (fun x => q x - pv x) := hu.sub hv
  have mv : MemLp (fun x => Lam * v x) 2 (volume.restrict U) := hv.memLp.const_mul _
  have hzeq : ∀ φ, IsTest U φ →
      ∫ x in U, (⟪σ • (q x - pv x), ∇ φ x⟫ + ⟪β x, q x - pv x⟫ * φ x) =
        ∫ x in U, Lam * v x * φ x := by
    intro φ hφ
    have mφ := hφ.memLp 2 (volume.restrict U)
    have mφ' := hφ.memLp_gradient 2 (volume.restrict U)
    have i1 : Integrable (fun x => ⟪σ • q x, ∇ φ x⟫ + ⟪β x, q x⟫ * φ x) (volume.restrict U) :=
      (integrable_inner (hu.gradMemLp.const_smul σ) mφ').add ((mβ hu.gradMemLp).integrable_mul mφ)
    have i2 : Integrable (fun x => ⟪σ • pv x, ∇ φ x⟫ + (⟪β x, pv x⟫ + Lam * v x) * φ x)
        (volume.restrict U) :=
      (integrable_inner (hv.gradMemLp.const_smul σ) mφ').add
        (((mβ hv.gradMemLp).add mv).integrable_mul mφ)
    have i3 : Integrable (fun x => Lam * v x * φ x) (volume.restrict U) := mv.integrable_mul mφ
    have i4 := i1.sub i2
    simp only [Pi.sub_def] at i4
    have e1 := (heq φ hφ).trans (hveq' φ _ hφ.isH10).symm
    rw [← sub_eq_zero, ← integral_sub i1 i2] at e1
    rw [← add_zero (∫ x in U, Lam * v x * φ x), ← e1, ← integral_add i3 i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_sub, inner_sub_left, inner_sub_right]
    ring
  have hV0 : 0 ≤ Lam * (c₁ * N) := by positivity
  have hz1 := sup_le_of_bounded hU hb hD hσ.1 hK0 hV0 hβm hβ mv
    (hv1.mono fun x hx => mul_le_mul_of_nonneg_left hx (sq_nonneg K)) hz hzeq
  have hz2 := sup_le_of_bounded hU hb hD hσ.1 hK0 hV0 hβm hβ mv.neg
    (hv2.mono fun x hx => by
      have := mul_le_mul_of_nonneg_left hx (sq_nonneg K)
      simp only [Pi.neg_apply]
      linarith) hz.neg (fun φ hφ => by
      simp only [Pi.neg_apply, neg_mul, integral_neg, ← hzeq φ hφ]
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_neg, inner_neg_left, inner_neg_right]
      ring)
  filter_upwards [hv1, hv2, hz1, hz2] with x h1 h2 h3 h4
  rw [hNe, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
  · simp only [Pi.neg_apply] at h4
    linarith
  · linarith

end PlanarDrift
