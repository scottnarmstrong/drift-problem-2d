module

public import PlanarDrift.Statements.Model.Gauge
import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
import PlanarDrift.Proofs.Model.Continuity.Joint
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Order
import PlanarDrift.Proofs.Model.SetupSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The mean `P_r f` as a function of the drift (`u.model.cont`), for `Model.Continuous`. Let
`bₙ → b` and `fₙ → f` almost everywhere, with common bounds. The difference of `u_n = P_r^{bₙ} fₙ`
and `u = P_r^b f` solves the equation for `bₙ` with the right side
`gₙ = fₙ - f - r² η (bₙ - b)·∇u`, which is bounded and tends to zero. By uniqueness it is
`P_r^{bₙ} gₙ`, and the kernels of the laws have a common integrable majorant (`Resolvent.Kernel`),
so it tends to zero at every point. The common moduli of continuity come from the formula
`u = (r⁻²-Δ)⁻¹(r⁻² f - η b·∇u)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

/-- The kernels of the resolvents have a common integrable majorant, for each `η` and `r`. -/
theorem exists_majorant (hK : Resolvent.Kernel.Stmt) (η : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ K : Plane → ℝ, Integrable K ∧ (Measurable K ∧ ∀ z, 0 ≤ K z) ∧
      ∀ b : Plane → Plane, Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → Measurable (Function.uncurry (greenDensity η b (r ^ 2)⁻¹)) ∧
        ∀ x y, x ≠ y → greenDensity η b (r ^ 2)⁻¹ x y ≤ ENNReal.ofReal (K (x - y)) := by
  obtain ⟨C, c, hc, H⟩ := hK (|η| * r)
  have hcr : 0 < c / r := by positivity
  have hdim : (0 : ℝ) < 2 := by norm_num
  refine ⟨fun z => |C| * (‖z‖ ^ (-(0 : ℝ)) * Real.exp (-(c / r * ‖z‖)) +
    r * (‖z‖ ^ (-(1 : ℝ)) * Real.exp (-(c / r * ‖z‖)))),
    ((Kernels.integrable_norm_rpow_mul_exp hdim hcr).add
      ((Kernels.integrable_norm_rpow_mul_exp (by norm_num) hcr).const_mul r)).const_mul _,
    ⟨by fun_prop, fun z => by positivity⟩, fun b hb hb1 => ⟨?_, fun x y hxy => ?_⟩⟩
  · rcases le_total 0 η with h0 | h0
    · exact (H η r b h0 hr (by rw [abs_of_nonneg h0]) hb hb1).1
    · have h1 := (H (-η) r (fun x => -b x) (by linarith) hr (by rw [abs_of_nonpos h0]) hb.neg
        (by simpa using hb1)).1
      rwa [KilledB.greenDensity_neg] at h1
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have key : greenDensity η b (r ^ 2)⁻¹ x y ≤
      ENNReal.ofReal (C * (1 + Real.posLog (r / ‖x - y‖)) * Real.exp (-(c * ‖x - y‖ / r))) := by
    rcases le_total 0 η with h0 | h0
    · exact (H η r b h0 hr (by rw [abs_of_nonneg h0]) hb hb1).2 x y hxy
    · have h1 := (H (-η) r (fun x => -b x) (by linarith) hr (by rw [abs_of_nonpos h0]) hb.neg
        (by simpa using hb1)).2 x y hxy
      rwa [KilledB.greenDensity_neg] at h1
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Real.posLog (r / ‖x - y‖) ≤ r / ‖x - y‖ := by
    rw [Real.posLog_def]
    exact max_le (by positivity) (Real.log_le_self (by positivity))
  have h2 : 0 ≤ Real.posLog (r / ‖x - y‖) := Real.posLog_nonneg
  have e : c * ‖x - y‖ / r = c / r * ‖x - y‖ := by ring
  beta_reduce
  rw [e, neg_zero, Real.rpow_zero, one_mul, Real.rpow_neg_one]
  calc _ ≤ |C| * (1 + r / ‖x - y‖) * Real.exp (-(c / r * ‖x - y‖)) := by
        gcongr
        exact le_abs_self C
    _ = _ := by ring

/-- `P_r f` against the majorant. -/
theorem abs_resolventMean_le {η r : ℝ} (hr : 0 < r) {b : Plane → Plane} {K : Plane → ℝ}
    (hK : ∀ z, 0 ≤ K z)
    (h : Measurable (Function.uncurry (greenDensity η b (r ^ 2)⁻¹)) ∧
      ∀ x y, x ≠ y → greenDensity η b (r ^ 2)⁻¹ x y ≤ ENNReal.ofReal (K (x - y)))
    {f : Plane → ℝ} (x : Plane) (hi : Integrable fun y => K (x - y) * |f y|) :
    |resolventMean η b r f x| ≤ (r ^ 2)⁻¹ * ∫ y, K (x - y) * |f y| := by
  have h0 : 0 ≤ ∫ y, K (x - y) * |f y| :=
    integral_nonneg fun y => mul_nonneg (hK _) (abs_nonneg _)
  rw [resolventMean, resolventLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => mul_nonneg (hK _) (abs_nonneg _))]
  refine (lintegral_withDensity_le_lintegral_mul _ h.1.of_uncurry_left _).trans
    (lintegral_mono_ae ?_)
  filter_upwards [Measure.ae_ne volume x] with y hy
  rw [Pi.mul_apply, ENNReal.ofReal_mul (hK _), Real.norm_eq_abs]
  exact mul_le_mul_left (h.2 x y hy.symm) _

/-- The difference of two weak solutions, for different drifts and right sides. -/
theorem weakSol_diff {U : Set Plane} {η θ : ℝ} {b b' : Plane → Plane} {f f' u v : Plane → ℝ}
    {p q : Plane → Plane} (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hb' : Measurable b') (hb1' : ∀ x, ‖b' x‖ ≤ 1) (hu : IsH1Loc U u p) (hv : IsH1Loc U v q)
    (hf : ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hf' : ∀ K, IsCompact K → K ⊆ U → MemLp f' 2 (volume.restrict K))
    (h1 : IsWeakDriftSol U η b θ f u p) (h2 : IsWeakDriftSol U η b' θ f' v q) :
    IsWeakDriftSol U η b θ (fun x => f x - f' x - η * ⟪b x - b' x, q x⟫) (fun x => u x - v x)
      (fun x => p x - q x) := by
  intro φ hφ
  have i1 := KilledB.integrableOn_lhs (η := η) (θ := θ) hU hb hb1 hu hφ
  have i2 := KilledB.integrableOn_lhs (η := η) (θ := θ) hU hb hb1 hv hφ
  have i3 := KilledB.integrableOn_lhs (η := η) (θ := θ) hU hb' hb1' hv hφ
  have i4 := KilledB.integrableOn_rhs hf hφ
  have i5 := KilledB.integrableOn_rhs hf' hφ
  have e1 : ∫ x in U, (f x - f' x - η * ⟪b x - b' x, q x⟫) * φ x = ((∫ x in U, f x * φ x) -
      ∫ x in U, f' x * φ x) - ((∫ x in U, (⟪q x, ∇ φ x⟫ + (η * ⟪b x, q x⟫ + θ * v x) * φ x)) -
        ∫ x in U, (⟪q x, ∇ φ x⟫ + (η * ⟪b' x, q x⟫ + θ * v x) * φ x)) := by
    rw [← integral_sub i4 i5, ← integral_sub i2 i3, ← integral_sub
      (show Integrable (fun x => f x * φ x - f' x * φ x) _ from i4.sub i5)
      (show Integrable (fun x => ⟪q x, ∇ φ x⟫ + (η * ⟪b x, q x⟫ + θ * v x) * φ x -
        (⟪q x, ∇ φ x⟫ + (η * ⟪b' x, q x⟫ + θ * v x) * φ x)) _ from i2.sub i3)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring
  rw [e1, ← h1 φ hφ, h2 φ hφ]
  have e2 := integral_sub i1 i2
  rw [show ∀ a c d : ℝ, a - c - (d - c) = a - d from fun a c d => by ring, ← e2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_sub_left, inner_sub_right]
  ring

theorem memLp_of_bdd {f : Plane → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f volume)
    (hB : ∀ᵐ x, |f x| ≤ B) (K : Set Plane) (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact MemLp.of_bound hf.restrict B (ae_restrict_of_ae hB)

/-- What is used about `u = P_r f` for a bounded `f`. -/
theorem mean_props (hS : Resolvent.Solves.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (B : ℝ) :
    ∃ M : ℝ,
      ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ f : Plane → ℝ,
      AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B) →
      (∀ x, Integrable f (resolventLaw η b r x)) ∧ ContDiff ℝ 1 (resolventMean η b r f) ∧
      (∀ x, |resolventMean η b r f x| ≤ M ∧ ‖∇ (resolventMean η b r f) x‖ ≤ M) ∧
      IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (resolventMean η b r f)
        (∇ (resolventMean η b r f)) := by
  obtain ⟨C, c, hc, H⟩ := hS (η * r)
  refine ⟨max (C * B) (C / r * B), fun b hb hb1 f hf hB => ?_⟩
  have h1 (z : Plane) := H η r b hη hr le_rfl hb hb1 f z B hf (hB.mono fun x hx => hx.trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans hx) (Real.one_le_exp (by positivity))))
  refine ⟨(h1 0).1, (h1 0).2.1, fun x => ?_, (h1 0).2.2.2⟩
  have h2 := (h1 x).2.2.1 x
  simp only [sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h2
  exact ⟨h2.1.trans (le_max_left _ _), h2.2.trans (le_max_right _ _)⟩

/-- `P_r f` tends to its value along drifts and functions which converge almost everywhere. -/
theorem tendsto_mean (hK : Resolvent.Kernel.Stmt) (hS : Resolvent.Solves.Stmt)
    (hQ : Resolvent.Unique.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) {B : ℝ}
    {bs : ℕ → Plane → Plane} {b : Plane → Plane} (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hlim : ∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) {fs : ℕ → Plane → ℝ} {f : Plane → ℝ}
    (hfs : ∀ n, AEStronglyMeasurable (fs n) volume ∧ ∀ᵐ x, |fs n x| ≤ B)
    (hf : AEStronglyMeasurable f volume) (hfB : ∀ᵐ x, |f x| ≤ B)
    (hflim : ∀ᵐ x, Tendsto (fun n => fs n x) atTop (𝓝 (f x))) (x : Plane) :
    Tendsto (fun n => resolventMean η (bs n) r (fs n) x) atTop (𝓝 (resolventMean η b r f x)) := by
  obtain ⟨M, hM⟩ := mean_props hS hη hr B
  obtain ⟨-, u1, u2, u3⟩ := hM b hb hb1 f hf hfB
  set u := resolventMean η b r f with hu
  set g : ℕ → Plane → ℝ := fun n y => fs n y - f y - r ^ 2 * (η * ⟪bs n y - b y, ∇ u y⟫) with hg
  have hgu := Basic.continuous_gradient u1
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    ((hfs n).1.sub hf).sub ((((((hbs n).1.sub hb).aestronglyMeasurable.inner
      hgu.aestronglyMeasurable)).const_mul η).const_mul _)
  set B' := 2 * B + r ^ 2 * (η * (2 * M)) with hB'
  have hgB (n : ℕ) : ∀ᵐ y, |g n y| ≤ B' := by
    filter_upwards [(hfs n).2, hfB] with y h1 h2
    have h3 : |⟪bs n y - b y, ∇ u y⟫| ≤ 2 * M := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h4 : ‖bs n y - b y‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [(hbs n).2 y, hb1 y])
      exact mul_le_mul h4 (u2 y).2 (norm_nonneg _) (by norm_num)
    have h5 : |r ^ 2 * (η * ⟪bs n y - b y, ∇ u y⟫)| ≤ r ^ 2 * (η * (2 * M)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg (sq_nonneg r)]
      gcongr
    calc _ ≤ |fs n y| + |f y| + |r ^ 2 * (η * ⟪bs n y - b y, ∇ u y⟫)| :=
          (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ _ := by linarith
  have key (n : ℕ) : resolventMean η (bs n) r (fs n) x - u x =
      resolventMean η (bs n) r (g n) x := by
    obtain ⟨-, v1, v2, v3⟩ := hM (bs n) (hbs n).1 (hbs n).2 (fs n) (hfs n).1 (hfs n).2
    obtain ⟨M', hM'⟩ := mean_props hS hη hr B'
    obtain ⟨-, w1, w2, w3⟩ := hM' (bs n) (hbs n).1 (hbs n).2 (g n) (hgm n) (hgB n)
    set v := resolventMean η (bs n) r (fs n)
    set w := resolventMean η (bs n) r (g n)
    have l1 := KilledB.isH1Loc_of_contDiff u1
    have l2 := KilledB.isH1Loc_of_contDiff v1
    have l3 := KilledB.isH1Loc_of_contDiff w1
    have s1 := weakSol_diff isOpen_univ (hbs n).1 (hbs n).2 hb hb1 l2 l1
      (fun K hK _ => (memLp_of_bdd (hfs n).1 (hfs n).2 K hK).const_mul _)
      (fun K hK _ => (memLp_of_bdd hf hfB K hK).const_mul _) v3 u3
    have e : (fun y => (r ^ 2)⁻¹ * fs n y - (r ^ 2)⁻¹ * f y - η * ⟪bs n y - b y, ∇ u y⟫) =
        fun y => (r ^ 2)⁻¹ * g n y := by
      funext y
      simp only [hg]
      field_simp
    rw [e] at s1
    have s2 := KilledB.weakSol_sub isOpen_univ (hbs n).1 (hbs n).2 (KilledB.isH1Loc_sub l2 l1) l3 s1
      w3
    obtain ⟨c, hc, hQ⟩ := hQ (η * r)
    have h0 := hQ η r (bs n) hη hr le_rfl (hbs n).1 (hbs n).2 _ _ 0 (M + M + M')
      (KilledB.isH1Loc_sub (KilledB.isH1Loc_sub l2 l1) l3) (.of_forall fun y => ?_) (Or.inl s2)
    · have h1 := Continuous.ae_eq_iff_eq volume
        ((v1.continuous.sub u1.continuous).sub w1.continuous) continuous_zero |>.1 h0
      have h2 := congrFun h1 x
      simp only [Pi.sub_apply, Pi.zero_apply] at h2
      linarith
    · have h1 : |v y - u y - w y| ≤ M + M + M' :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (v2 y).1 (u2 y).1)) (w2 y).1)
      exact h1.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h1)
        (Real.one_le_exp (by positivity)))
  obtain ⟨K, hK1, ⟨-, hK2⟩, hK3⟩ := exists_majorant hK η hr
  have hKx : Integrable fun y => K (x - y) := hK1.comp_sub_left x
  have h1 (n : ℕ) : Integrable fun y => K (x - y) * |g n y| :=
    hKx.mul_bdd (c := B') (hgm n).norm ((hgB n).mono fun y hy => by simpa using hy)
  have h2 : Tendsto (fun n => (r ^ 2)⁻¹ * ∫ y, K (x - y) * |g n y|) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ∫ y, K (x - y) * |g n y|) atTop (𝓝 (∫ _ : Plane, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun y => K (x - y) * B')
        (fun n => (h1 n).aestronglyMeasurable) (hKx.mul_const _) (fun n => (hgB n).mono
          fun y hy => ?_) ?_
      · rw [norm_mul, Real.norm_of_nonneg (hK2 _), Real.norm_eq_abs, abs_abs]
        exact mul_le_mul_of_nonneg_left hy (hK2 _)
      · filter_upwards [hlim, hflim] with y h4 h5
        have h6 : Tendsto (fun n => g n y) atTop (𝓝 0) := by
          have h7 : Tendsto (fun n => bs n y - b y) atTop (𝓝 0) := by
            simpa using h4.sub_const (b y)
          have h8 := (((h7.inner (tendsto_const_nhds (x := ∇ u y))).const_mul η).const_mul (r ^ 2))
          have h9 := (h5.sub_const (f y)).sub h8
          rwa [inner_zero_left, mul_zero, mul_zero, sub_self, sub_zero] at h9
        simpa using h6.abs.const_mul (K (x - y))
    simpa using h3.const_mul (r ^ 2)⁻¹
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) h2)
  rw [key, Real.norm_eq_abs]
  exact abs_resolventMean_le hr hK2 (hK3 (bs n) (hbs n).1 (hbs n).2) x (h1 n)

/-- `P_r f` and its gradient are convolutions of `G` and `∇G` with a function whose bound does not
depend on the drift. -/
theorem exists_rep (hS : Resolvent.Solves.Stmt) (hQ : Resolvent.Unique.Stmt) {η r : ℝ} (hη : 0 ≤ η)
    (hr : 0 < r) (B : ℝ) :
    ∃ B' : ℝ,
      ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ f : Plane → ℝ,
      AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B) → ∃ F : Plane → ℝ,
        AEStronglyMeasurable F volume ∧ (∀ᵐ x, ‖F x‖ ≤ B') ∧
        (∀ x, resolventMean η b r f x = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * F y) ∧
        ∀ x, ∇ (resolventMean η b r f) x = ∫ y, F y • ∇ (yukawa (r ^ 2)⁻¹) (x - y) := by
  obtain ⟨M, hM⟩ := mean_props hS hη hr B
  refine ⟨(r ^ 2)⁻¹ * B + η * M, fun b hb hb1 f hf hB => ?_⟩
  obtain ⟨-, u1, u2, u3⟩ := hM b hb hb1 f hf hB
  set u := resolventMean η b r f with hu
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hgu := Basic.continuous_gradient u1
  set F : Plane → ℝ := fun y => (r ^ 2)⁻¹ * f y - η * ⟪b y, ∇ u y⟫ with hF
  have hFm : AEStronglyMeasurable F volume := (hf.const_mul _).sub
    ((hb.aestronglyMeasurable.inner hgu.aestronglyMeasurable).const_mul η)
  have hFB : ∀ᵐ x, |F x| ≤ (r ^ 2)⁻¹ * B + η * M := hB.mono fun x hx => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_nonneg hη]
    have h1 : |⟪b x, ∇ u x⟫| ≤ M := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hb1 x) (u2 x).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
    gcongr
  obtain ⟨w1, w2, w3, -, w5⟩ := (Bg.YukawaConv.proof _ hθ).1 F
    (fun x => ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * F y) _ hFm hFB fun _ => rfl
  set w : Plane → ℝ := fun x => ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * F y with hw
  have l1 := KilledB.isH1Loc_of_contDiff u1
  have l3 := KilledB.isH1Loc_of_contDiff w1
  have hF2 (K : Set Plane) (hK : IsCompact K) (_ : K ⊆ univ) := memLp_of_bdd hFm hFB K hK
  have s1 : IsWeakDriftSol univ 0 (0 : Plane → Plane) (r ^ 2)⁻¹ F u (∇ u) := fun φ hφ => by
    have i1 := KilledB.integrableOn_lhs (η := η) (θ := (r ^ 2)⁻¹) isOpen_univ hb hb1 l1 hφ
    have i2 := KilledB.integrableOn_lhs (η := 0) (θ := (r ^ 2)⁻¹) (b := 0) isOpen_univ
      measurable_const (by simp) l1 hφ
    have i3 := KilledB.integrableOn_rhs hF2 hφ
    have i4 := KilledB.integrableOn_rhs
      (fun K hK (_ : K ⊆ univ) => (memLp_of_bdd hf hB K hK).const_mul (r ^ 2)⁻¹) hφ
    have h1 := integral_sub i1 i4
    rw [sub_eq_zero.2 (u3 φ hφ)] at h1
    rw [← sub_eq_zero, ← integral_sub i2 i3]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h1
    simp only [hF, Pi.zero_apply]
    ring
  have s2 : IsWeakDriftSol univ 0 (0 : Plane → Plane) (r ^ 2)⁻¹ F w (∇ w) := fun φ hφ => by
    have h1 := w5 φ hφ
    simp only [Measure.restrict_univ]
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.zero_apply]
    ring
  have s3 := KilledB.weakSol_sub isOpen_univ measurable_const (by simp) l1 l3 s1 s2
  obtain ⟨c, hc, hQ⟩ := hQ (0 * r)
  have h0 := hQ 0 r 0 le_rfl hr le_rfl measurable_const (by simp) _ _ 0
    (M + ((r ^ 2)⁻¹ * B + η * M) / (r ^ 2)⁻¹) (KilledB.isH1Loc_sub l1 l3)
    (.of_forall fun y => ?_) (Or.inl s3)
  · have h1 := Continuous.ae_eq_iff_eq volume (u1.continuous.sub w1.continuous) continuous_zero
      |>.1 h0
    have h2 : u = w := sub_eq_zero.1 h1
    exact ⟨F, hFm, hFB, fun x => congrFun h2 x, fun x => by rw [h2]; exact w3 x⟩
  · have h1 : |u y - w y| ≤ M + ((r ^ 2)⁻¹ * B + η * M) / (r ^ 2)⁻¹ :=
      (abs_sub _ _).trans (add_le_add (u2 y).1 (w2 y))
    exact h1.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h1)
      (Real.one_le_exp (by positivity)))

/-- The last clause of `Model.Continuous`. -/
theorem continuous_mean (hK : Resolvent.Kernel.Stmt) (hS : Resolvent.Solves.Stmt)
    (hQ : Resolvent.Unique.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) {f : Drift → Plane → ℝ}
    {B : ℝ} (hf : ∀ b, AEStronglyMeasurable (f b) volume ∧ ∀ᵐ x, |f b x| ≤ B)
    (hlim : ∀ (bs : ℕ → Drift) (b : Drift), (∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) →
      ∀ᵐ x, Tendsto (fun n => f (bs n) x) atTop (𝓝 (f b x))) :
    (Continuous fun q : Drift × Plane => resolventMean η q.1 r (f q.1) q.2) ∧
      Continuous fun q : Drift × Plane => ∇ (resolventMean η q.1 r (f q.1)) q.2 := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨B', hB'⟩ := exists_rep hS hQ hη hr B
  choose F F1 F2 F3 F4 using fun b : Drift =>
    hB' b b.measurable_coe b.norm_value_le (f b) (hf b).1 (hf b).2
  obtain ⟨M, hM⟩ := mean_props hS hη hr B
  have hd (b : Drift) := (hM b b.measurable_coe b.norm_value_le (f b) (hf b).1 (hf b).2).2.1
  have hv (x : Plane) (bs : ℕ → Drift) (b : Drift)
      (h : ∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) :
      Tendsto (fun n => resolventMean η (bs n) r (f (bs n)) x) atTop
        (𝓝 (resolventMean η b r (f b) x)) :=
    tendsto_mean hK hS hQ hη hr (fun n => ⟨(bs n).measurable_coe, (bs n).norm_value_le⟩)
      b.measurable_coe b.norm_value_le h (fun n => hf _) (hf b).1 (hf b).2 (hlim bs b h) x
  have hG (x : Plane) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (b : Drift) (y : Plane), dist y x < δ →
      dist (∇ (resolventMean η b r (f b)) y) (∇ (resolventMean η b r (f b)) x) < ε := by
    obtain ⟨δ, hδ, H⟩ := exists_conv_modulus (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun k e => by simp [norm_smul, mul_comm]) (Kernels.integrable_gradient_yukawa hθ) B' hε
    refine ⟨δ, hδ, fun b y hy => ?_⟩
    rw [F4, F4]
    exact H (F b) (F1 b) (F2 b) x y hy
  refine ⟨continuous_joint (F := fun (b : Drift) x => resolventMean η b r (f b) x)
    (fun x => Drift.continuous_of_ae fun bs b h => hv x bs b h) fun x ε hε => ?_,
    continuous_joint (F := fun (b : Drift) x => ∇ (resolventMean η b r (f b)) x)
      (fun x => Drift.continuous_of_ae fun bs b h => ?_) hG⟩
  · obtain ⟨δ, hδ, H⟩ := exists_conv_modulus (ContinuousLinearMap.mul ℝ ℝ)
      (fun k e => by simp) (Kernels.integrable_yukawa hθ) B' hε
    refine ⟨δ, hδ, fun b y hy => ?_⟩
    rw [F3, F3]
    exact H (F b) (F1 b) (F2 b) x y hy
  · refine tendsto_gradient (fun n => (hd _).differentiable one_ne_zero)
      ((hd b).differentiable one_ne_zero) (fun y => hv y bs b h) fun ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hG x ε hε
    refine ⟨δ, hδ, fun y hy => ⟨fun n => ?_, ?_⟩⟩
    · rw [← dist_eq_norm]; exact (H _ y hy).le
    · rw [← dist_eq_norm]; exact (H _ y hy).le

end PlanarDrift.ModelCont
