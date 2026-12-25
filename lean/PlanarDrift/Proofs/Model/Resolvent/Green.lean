module

public import PlanarDrift.Proofs.Model.Resolvent.Born

/-! The second series of the resolvent (§7.3): the measures `green η b θ x` have the mass
`θ⁻¹`, and `u = greenOp h`, the integral of a bounded function, satisfies
`u = bornOp (h + 16η² u)`. So it is of class `C¹` and solves `(θ+𝓛)u = h`, for every `θ > 0`. -/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η θ Λ : ℝ} {b : Plane → Plane} {H H' : ℝ} {h h' : Plane → ℝ}

/-- The hypotheses of the statements on the resolvent, with `θ = r⁻²`. -/
structure IsData (η θ : ℝ) (b : Plane → Plane) : Prop where
  eta_nonneg : 0 ≤ η
  pos : 0 < θ
  meas : Measurable b
  norm_le : ∀ x, ‖b x‖ ≤ 1

theorem IsData.isBase (hD : IsData η θ b) : IsBase η (θ + 16 * η ^ 2) b :=
  ⟨hD.eta_nonneg, by have := hD.pos; positivity, by linarith [hD.pos], hD.meas, hD.norm_le⟩

/-! ### Linearity and the sharp bound of `bornOp` -/

theorem integrable_bornKer_mul (hB : IsBase η Λ b) (hh : IsBdd H h) (x : Plane) :
    Integrable fun y => bornKer η b Λ x y * h y :=
  (integrable_bornKer hB x).mul_bdd (c := H) hh.meas.aestronglyMeasurable (.of_forall hh.le)

theorem isBdd_one : IsBdd 1 fun _ : Plane => (1 : ℝ) := ⟨measurable_const, fun _ => by simp⟩

theorem conv_one (hΛ : 0 < Λ) : conv Λ (fun _ => 1) = fun _ => Λ⁻¹ := by
  funext x
  simp only [conv, mul_one]
  rw [integral_sub_left_eq_self (yukawa Λ) volume x, Kernels.integral_yukawa hΛ]

/-- `B 1 = 1/Λ`, since the integral of `∇A` is zero. -/
theorem integral_bornKer (hB : IsBase η Λ b) (x : Plane) : ∫ y, bornKer η b Λ x y = Λ⁻¹ := by
  have hg : gconv Λ (fun _ => 1) = 0 := by
    rw [← gradient_conv hB.pos isBdd_one, conv_one hB.pos]
    funext x
    simp [gradient]
  have h1 := conv_eq_bornOp hB isBdd_one isBdd_one fun z => by
    rw [stepOp, hg]; simp
  have h2 := congrFun h1 x
  rw [conv_one hB.pos] at h2
  simpa [bornOp] using h2.symm

/-! ### The densities -/

theorem measurable_bornDensity (hB : IsBase η Λ b) :
    Measurable (Function.uncurry (bornDensity η b Λ)) := (measurable_bornKer hB).ennreal_ofReal

theorem lintegral_bornDensity (hB : IsBase η Λ b) (x : Plane) :
    ∫⁻ y, bornDensity η b Λ x y = ENNReal.ofReal Λ⁻¹ := by
  rw [← integral_bornKer hB x]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_bornKer hB x)
    (bornKer_nonneg_ae hB x)).symm

theorem measurable_right {F : Plane → Plane → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (x : Plane) : Measurable (F x) := hF.comp measurable_prodMk_left

theorem measurable_left {F : Plane → Plane → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (y : Plane) : Measurable fun x => F x y := hF.comp measurable_prodMk_right

theorem measurable_lintegral_mul {F G : Plane → Plane → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry fun x y => ∫⁻ z, F x z * G z y) := by
  have h1 : Measurable fun p : (Plane × Plane) × Plane => F p.1.1 p.2 * G p.2 p.1.2 :=
    (measurable_uncurry_comp hF measurable_fst.fst measurable_snd).mul
      (measurable_uncurry_comp hG measurable_snd measurable_fst.snd)
  exact h1.lintegral_prod_right'

/-- Tonelli for a product of three kernels. -/
theorem lintegral_mul_assoc {F G K : Plane → Plane → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G)) (hK : Measurable (Function.uncurry K)) (x y : Plane) :
    ∫⁻ z, (∫⁻ w, F x w * G w z) * K z y = ∫⁻ w, F x w * ∫⁻ z, G w z * K z y := by
  have h1 : ∀ z, (∫⁻ w, F x w * G w z) * K z y = ∫⁻ w, F x w * (G w z * K z y) := fun z => by
    rw [← lintegral_mul_const]
    · simp only [mul_assoc]
    · exact (measurable_right hF _).mul
        (measurable_left hG _)
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul]
    exact (measurable_right hG _).mul
      (measurable_left hK _)
  · exact ((measurable_uncurry_comp hF measurable_const measurable_snd).mul
      ((measurable_uncurry_comp hG measurable_snd measurable_fst).mul
        (measurable_uncurry_comp hK measurable_fst measurable_const))).aemeasurable

variable {m : ℝ}

theorem observedTerm_succ (k : ℕ) (x y : Plane) :
    observedTerm η b θ m univ (k + 1) x y = ENNReal.ofReal m *
      ∫⁻ z, observedTerm η b θ m univ k x z * bornDensity η b (θ + m) z y := by
  rw [observedTerm, setLIntegral_univ]

theorem measurable_observedTerm (hB : IsBase η (θ + m) b) (k : ℕ) :
    Measurable (Function.uncurry (observedTerm η b θ m univ k)) := by
  induction k with
  | zero => exact measurable_bornDensity hB
  | succ k ih =>
    have h1 := (measurable_lintegral_mul ih (measurable_bornDensity hB)).const_mul
      (ENNReal.ofReal m)
    have h2 : Function.uncurry (observedTerm η b θ m univ (k + 1)) = fun p =>
        ENNReal.ofReal m * Function.uncurry (fun x y =>
          ∫⁻ z, observedTerm η b θ m univ k x z * bornDensity η b (θ + m) z y) p :=
      funext fun p => observedTerm_succ k p.1 p.2
    rw [h2]
    exact h1

theorem observedTerm_succ' (hB : IsBase η (θ + m) b) (k : ℕ) (x y : Plane) :
    observedTerm η b θ m univ (k + 1) x y = ENNReal.ofReal m *
      ∫⁻ z, bornDensity η b (θ + m) x z * observedTerm η b θ m univ k z y := by
  induction k generalizing y with
  | zero => exact observedTerm_succ 0 x y
  | succ k ih =>
    have hm := measurable_observedTerm hB k
    have hb := measurable_bornDensity hB
    rw [observedTerm_succ]
    simp_rw [ih, observedTerm_succ k _ y, mul_assoc, mul_left_comm _ (ENNReal.ofReal m)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_assoc hb hm hb]

theorem measurable_greenDensity (hD : IsData η θ b) :
    Measurable (Function.uncurry (greenDensity η b θ)) :=
  Measurable.tsum fun k => measurable_observedTerm hD.isBase k

/-- `G = B + m B G`. -/
theorem greenDensity_eq_left (hD : IsData η θ b) (x y : Plane) :
    greenDensity η b θ x y = bornDensity η b (θ + 16 * η ^ 2) x y + ENNReal.ofReal (16 * η ^ 2) *
      ∫⁻ z, bornDensity η b (θ + 16 * η ^ 2) x z * greenDensity η b θ z y := by
  have hB := hD.isBase
  rw [greenDensity, observedDensity, tsum_eq_zero_add' ENNReal.summable]
  congr 1
  simp_rw [observedTerm_succ' hB, ENNReal.tsum_mul_left, greenDensity, observedDensity,
    ← ENNReal.tsum_mul_left]
  have hs : ∀ k, AEMeasurable (fun z => bornDensity η b (θ + 16 * η ^ 2) x z *
      observedTerm η b θ (16 * η ^ 2) univ k z y) volume := fun k =>
    ((measurable_right (measurable_bornDensity hB) x).mul
      (measurable_left (measurable_observedTerm hB k) y)).aemeasurable
  rw [lintegral_tsum hs, ENNReal.tsum_mul_left]

theorem lintegral_observedTerm (hB : IsBase η (θ + m) b) (hm : 0 ≤ m) (k : ℕ) (x : Plane) :
    ∫⁻ y, observedTerm η b θ m univ k x y =
      ENNReal.ofReal ((m / (θ + m)) ^ k * (θ + m)⁻¹) := by
  have hp := hB.pos
  induction k with
  | zero => rw [pow_zero, one_mul]; exact lintegral_bornDensity hB x
  | succ k ih =>
    have h1 := measurable_observedTerm hB k
    have h2 := measurable_bornDensity hB
    simp_rw [observedTerm_succ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
      ((measurable_uncurry_comp h1 measurable_const measurable_snd).mul
        (measurable_uncurry_comp h2 measurable_snd measurable_fst)).aemeasurable]
    have h3 : ∀ z, ∫⁻ y, observedTerm η b θ m univ k x z * bornDensity η b (θ + m) z y =
        observedTerm η b θ m univ k x z * ENNReal.ofReal (θ + m)⁻¹ := fun z => by
      rw [lintegral_const_mul _ (measurable_right h2 _),
        lintegral_bornDensity hB]
    simp_rw [h3]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ih, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hm]
    congr 1
    rw [pow_succ]
    ring

theorem lintegral_greenDensity (hD : IsData η θ b) (x : Plane) :
    ∫⁻ y, greenDensity η b θ x y = ENNReal.ofReal θ⁻¹ := by
  have hB := hD.isBase
  have hθ := hD.pos
  have hm : 0 ≤ 16 * η ^ 2 := by positivity
  set m := 16 * η ^ 2 with hmd
  have h1 : m / (θ + m) < 1 := (div_lt_one hB.pos).2 (by linarith)
  have h0 : 0 ≤ m / (θ + m) := by positivity
  have hp := hB.pos
  simp only [greenDensity, observedDensity, ← hmd]
  rw [lintegral_tsum fun k => (measurable_right (measurable_observedTerm hB k) _).aemeasurable]
  simp_rw [lintegral_observedTerm hB hm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one h0 h1).mul_right _), tsum_mul_right,
    tsum_geometric_of_lt_one h0 h1]
  congr 1
  have : 1 - m / (θ + m) = θ / (θ + m) := by field_simp; ring
  rw [this]
  field_simp

/-! ### The kernels as measures -/

theorem measurable_withDensity {F : Plane → Plane → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => (volume : Measure Plane).withDensity (F x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [withDensity_apply _ hs]
  exact hF.lintegral_prod_right' (ν := volume.restrict s)

/-- `(Λ+𝓛)⁻¹` as a kernel, at the base length. -/
@[expose] noncomputable def bornK (hB : IsBase η Λ b) : Kernel Plane Plane :=
  ⟨fun x => volume.withDensity (bornDensity η b Λ x),
    measurable_withDensity (measurable_bornDensity hB)⟩

/-- `(θ+𝓛)⁻¹` as a kernel. -/
@[expose] noncomputable def greenK (hD : IsData η θ b) : Kernel Plane Plane :=
  ⟨green η b θ, measurable_withDensity (measurable_greenDensity hD)⟩

theorem green_univ (hD : IsData η θ b) (x : Plane) : green η b θ x univ = ENNReal.ofReal θ⁻¹ := by
  rw [green, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_greenDensity hD]

theorem isFiniteMeasure_green (hD : IsData η θ b) (x : Plane) : IsFiniteMeasure (green η b θ x) :=
  ⟨by rw [green_univ hD]; exact ENNReal.ofReal_lt_top⟩

theorem isFiniteKernel_greenK (hD : IsData η θ b) : IsFiniteKernel (greenK hD) :=
  ⟨⟨ENNReal.ofReal θ⁻¹, ENNReal.ofReal_lt_top, fun x => (green_univ hD x).le⟩⟩

theorem isFiniteKernel_bornK (hB : IsBase η Λ b) : IsFiniteKernel (bornK hB) :=
  ⟨⟨ENNReal.ofReal Λ⁻¹, ENNReal.ofReal_lt_top, fun x => by
    change volume.withDensity (bornDensity η b Λ x) univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_bornDensity hB]⟩⟩

theorem green_eq (hD : IsData η θ b) (x : Plane) : green η b θ x = bornK hD.isBase x +
    ENNReal.ofReal (16 * η ^ 2) • (greenK hD ∘ₖ bornK hD.isBase) x := by
  have hb := measurable_bornDensity hD.isBase
  have hg := measurable_greenDensity hD
  ext s hs
  have h1 : Measurable fun z => green η b θ z s :=
    (Measure.measurable_coe hs).comp (measurable_withDensity hg)
  rw [Measure.add_apply, Measure.smul_apply, Kernel.comp_apply' _ _ _ hs, green,
    withDensity_apply _ hs]
  change _ = volume.withDensity (bornDensity η b _ x) s + _ • ∫⁻ z, green η b θ z s
    ∂(volume.withDensity (bornDensity η b _ x))
  have hbx : Measurable (bornDensity η b (θ + 16 * η ^ 2) x) :=
    measurable_right hb _
  rw [withDensity_apply _ hs, lintegral_withDensity_eq_lintegral_mul _ hbx h1]
  simp_rw [greenDensity_eq_left hD x]
  rw [lintegral_add_left hbx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
  congr 2
  rw [lintegral_lintegral_swap ((measurable_uncurry_comp hb measurable_const measurable_snd).mul
        (measurable_uncurry_comp hg measurable_snd measurable_fst)).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_const_mul _ (measurable_right hg _),
    Pi.mul_apply, green, withDensity_apply _ hs]

/-! ### The operator on bounded functions -/

/-- `(θ+𝓛)⁻¹h`. -/
@[expose] noncomputable def greenOp (η : ℝ) (b : Plane → Plane) (θ : ℝ) (h : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∫ y, h y ∂(green η b θ x)

theorem IsBdd.integrable (hh : IsBdd H h) (μ : Measure Plane) [IsFiniteMeasure μ] :
    Integrable h μ :=
  Integrable.of_bound hh.meas.aestronglyMeasurable H (.of_forall hh.le)

theorem isBdd_greenOp (hD : IsData η θ b) (hh : IsBdd H h) :
    IsBdd (H / θ) (greenOp η b θ h) := by
  have := isFiniteKernel_greenK hD
  constructor
  · exact (hh.meas.stronglyMeasurable.integral_kernel (κ := greenK hD)).measurable
  · intro x
    have := isFiniteMeasure_green hD x
    refine (norm_integral_le_of_norm_le_const (f := h) (C := H) (.of_forall hh.le)).trans
      (le_of_eq ?_)
    have hθ := hD.pos
    rw [measureReal_def, green_univ hD, ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

theorem integral_bornK (hB : IsBase η Λ b) (x : Plane) :
    ∫ y, h y ∂(bornK hB x) = bornOp η b Λ h x := by
  change ∫ y, h y ∂(volume.withDensity (bornDensity η b Λ x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_right (measurable_bornDensity hB) _)
    (.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [bornKer_nonneg_ae hB x] with y hy
  change (ENNReal.ofReal (bornKer η b Λ x y)).toReal • h y = _
  rw [ENNReal.toReal_ofReal hy, smul_eq_mul]

theorem greenOp_eq (hD : IsData η θ b) (hh : IsBdd H h) : greenOp η b θ h =
    bornOp η b (θ + 16 * η ^ 2) fun y => h y + 16 * η ^ 2 * greenOp η b θ h y := by
  funext x
  have hB := hD.isBase
  have := isFiniteKernel_greenK hD
  have := isFiniteKernel_bornK hB
  have hg := isBdd_greenOp hD hh
  have i1 := hh.integrable (bornK hB x)
  have i2 := hh.integrable ((greenK hD ∘ₖ bornK hB) x)
  rw [greenOp, green_eq hD, integral_add_measure i1 (i2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, Kernel.integral_comp i2, ENNReal.toReal_ofReal (by positivity)]
  change _ + _ • ∫ x, greenOp η b θ h x ∂(bornK hB x) = _
  rw [integral_bornK hB, integral_bornK hB]
  simp only [bornOp, mul_add, mul_left_comm _ (16 * η ^ 2)]
  rw [integral_add (integrable_bornKer_mul hB hh x) ((integrable_bornKer_mul hB hg x).const_mul _),
    integral_const_mul, smul_eq_mul]

/-- `u = greenOp h` is `A q` with `q = h + 16η² u - η b·∇u`. -/
theorem greenOp_conv (hD : IsData η θ b) (hh : IsBdd H h) : ∃ (q : Plane → ℝ) (Q : ℝ),
    IsBdd Q q ∧ greenOp η b θ h = conv (θ + 16 * η ^ 2) q ∧
    ∀ x, q x = h x - η * ⟪b x, ∇ (greenOp η b θ h) x⟫ + 16 * η ^ 2 * greenOp η b θ h x := by
  have hB := hD.isBase
  have hf := hh.add ((isBdd_greenOp hD hh).const_mul (16 * η ^ 2))
  have hs := isBdd_source hB hf
  have e := (greenOp_eq hD hh).trans (bornOp_eq hB hf)
  refine ⟨_, _, hs, e, fun x => ?_⟩
  conv_rhs => rw [e, gradient_conv hB.pos hs, ← e]
  rw [source_eq hB hf, stepOp]
  ring

/-- `u = (θ+𝓛)⁻¹h` is of class `C¹` with a bounded gradient, and it solves the equation. -/
theorem greenOp_facts (hD : IsData η θ b) (hh : IsBdd H h) :
    ContDiff ℝ 1 (greenOp η b θ h) ∧ (∃ P, ∀ x, ‖∇ (greenOp η b θ h) x‖ ≤ P) ∧
      IsWeakDriftSol univ η b θ h (greenOp η b θ h) (∇ (greenOp η b θ h)) := by
  obtain ⟨q, Q, hq, e, hqe⟩ := greenOp_conv hD hh
  have hΛ := hD.isBase.pos
  rw [e] at hqe ⊢
  refine ⟨contDiff_conv hΛ hq, ⟨Q * (Real.pi / 2 / √(θ + 16 * η ^ 2)), fun x => ?_⟩,
    weak_of_conv hΛ hq hh fun x => ?_⟩
  · rw [gradient_conv hΛ hq]
    exact norm_gconv_le hΛ hq x
  · rw [add_sub_cancel_left]
    exact hqe x

end PlanarDrift.Res
