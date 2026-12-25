module

public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Density.AssemblySquares
public import PlanarDrift.Proofs.Density.Octave.Minkowski
public import PlanarDrift.Proofs.Density.Octave.Ring

/-! The residual tested against a field: (3.3) in the weak form, §9.1, and
the bound of `∫ 𝐞_ℓ·G` in `L²(μ)` by clause (R), as at §9.1 and §9.1. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

/-! ### Integration by parts -/

/-- `∫ e·∇w = -∫ (∇·e) w` for `w ∈ H¹₀` of a square and a field `e` of class `C¹`. -/
lemma integral_inner_eq_neg_divergence {e : Plane → Plane} (he : ContDiff ℝ 1 e) {z : Plane}
    {l : ℝ} {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 (openSquare z l) w r) :
    ∫ x in openSquare z l, ⟪e x, r x⟫ = -∫ x in openSquare z l, divergence e x * w x := by
  set U := openSquare z l with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hUb : Bornology.IsBounded U := Spaces.isBounded_openSquare z l
  have hcont {f : Plane → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict U) := by
    obtain ⟨M, hM⟩ := (hUb.isCompact_closure.image_of_continuousOn hf.continuousOn).isBounded
      |>.exists_norm_le
    have : IsFiniteMeasure (volume.restrict U) := Spaces.isFiniteMeasure_openSquare z l
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    exact (ae_restrict_iff' hUo.measurableSet).2 (.of_forall fun x hx =>
      hM _ ⟨x, subset_closure hx, rfl⟩)
  have hci (i : Fin 2) : ContDiff ℝ 1 fun x => e x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp he
  have hd : Differentiable ℝ e := he.differentiable (by norm_num)
  have hf (i j : Fin 2) (x : Plane) : fderiv ℝ (fun x => e x i) x (EuclideanSpace.single j 1) =
      fderiv ℝ e x (EuclideanSpace.single j 1) i := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hd x).hasFDerivAt
    have h2 := h.fderiv
    change fderiv ℝ (fun x => e x i) x = _ at h2
    rw [h2]; rfl
  have hc' : Continuous (fderiv ℝ e) := he.continuous_fderiv (by norm_num)
  have hdc (i j : Fin 2) : Continuous fun x => fderiv ℝ e x (EuclideanSpace.single j 1) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hc'.clm_apply continuous_const)
  have hg (i : Fin 2) : MemLp (∇ fun x => e x i) 2 (volume.restrict U) := by
    have h2 : Continuous (∇ fun x => e x i) :=
      (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        ((hci i).continuous_fderiv (by norm_num))
    obtain ⟨M, hM⟩ := (hUb.isCompact_closure.image_of_continuousOn h2.continuousOn).isBounded
      |>.exists_norm_le
    have : IsFiniteMeasure (volume.restrict U) := Spaces.isFiniteMeasure_openSquare z l
    refine MemLp.of_bound h2.aestronglyMeasurable M ?_
    exact (ae_restrict_iff' hUo.measurableSet).2 (.of_forall fun x hx =>
      hM _ ⟨x, subset_closure hx, rfl⟩)
  have key (i : Fin 2) : ∫ x in U, e x i * r x i =
      -∫ x in U, fderiv ℝ e x (EuclideanSpace.single i 1) i * w x := by
    have h := Bg.H1Parts.proof U hUo _ _ _ _ (Bg.H1OfContDiff.proof U hUo _
      (hci i).contDiffOn (hcont (hci i).continuous) (hg i)) hw i
    simpa only [Spaces.gradient_apply, hf] using h
  have i1 (i : Fin 2) : Integrable (fun x => e x i * r x i) (volume.restrict U) :=
    (hcont (hci i).continuous).integrable_mul (Spaces.memLp_apply hw.gradMemLp i)
  have i2 (i : Fin 2) : Integrable (fun x => fderiv ℝ e x (EuclideanSpace.single i 1) i * w x)
      (volume.restrict U) := (hcont (hdc i i)).integrable_mul hw.memLp
  calc _ = ∫ x in U, (e x 0 * r x 0 + e x 1 * r x 1) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        ring
    _ = _ := by
        rw [integral_add (i1 0) (i1 1), key, key, ← neg_add, ← integral_add (i2 0) (i2 1)]
        congr 1
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [divergence]
        ring

/-- (3.3) tested with a function in `H¹₀` of a square. -/
lemma integral_residual_inner (hD : Gauge.Divergence.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (b : Drift) {z : Plane} {l : ℝ} {w : Plane → ℝ} {p : Plane → Plane}
    (hw : IsH10 (openSquare z l) w p) :
    ∫ x in openSquare z l, (density η b r x - 1) * w x =
      -(r ^ 2 * ∫ x in openSquare z l, ⟪residual η b r x, p x⟫) := by
  obtain ⟨h1, h2⟩ := hD η r b hη hr b.measurable_coe b.norm_value_le
  rw [integral_inner_eq_neg_divergence h1 hw, mul_neg, neg_neg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← h2 x]
  ring

/-- (3.3) tested with a test function in the plane. -/
lemma integral_residual_gradient (hD : Gauge.Divergence.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (b : Drift) {f : Plane → ℝ} (hf : IsTest univ f) :
    ∫ x, (density η b r x - 1) * f x = -(r ^ 2 * ∫ x, ⟪residual η b r x, ∇ f x⟫) := by
  obtain ⟨R, -, hR⟩ := Spaces.exists_subset_openSquare hf.compact.isCompact.isBounded
  have hf' : IsTest (openSquare 0 R) f := ⟨hf.contDiff, hf.compact, hR⟩
  have h := integral_residual_inner hD hη hr b hf'.isH10
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf'.eq_zero_of_notMem hx, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf'.gradient_eq_zero_of_notMem hx, inner_zero_right]] at h

/-! ### The second moment -/

/-- The bound of `𝐞_r(x)` in `L²(μ)` from clause (R). -/
lemma lintegral_residual_sq_le {μ : Measure Drift} {Q η Cst P r : ℝ} (hr : 0 < r)
    (h : InductionAt μ Q η Cst P r) (x : Plane) :
    ∫⁻ b : Drift, ‖residual η b r x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (√(Cst * coupling η Q r) / r) ^ 2 := by
  have h1 (b : Drift) : ‖residual η b r x‖ₑ ≤ ENNReal.ofReal r⁻¹ * residualNorm η r x b := by
    calc _ = ENNReal.ofReal r⁻¹ * ‖r • residual η b r x‖ₑ := by
          rw [enorm_smul, ← mul_assoc, Real.enorm_eq_ofReal hr.le,
            ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr; exact enorm_smul_residual_le hr x b
  calc _ ≤ ∫⁻ b : Drift, ENNReal.ofReal r⁻¹ ^ 2 * residualNorm η r x b ^ 2 ∂μ :=
        lintegral_mono fun b => by rw [← mul_pow]; gcongr; exact h1 b
    _ = ENNReal.ofReal r⁻¹ ^ 2 * ∫⁻ b : Drift, residualNorm η r x b ^ 2 ∂μ :=
        lintegral_const_mul' _ _ (by finiteness)
    _ ≤ ENNReal.ofReal r⁻¹ ^ 2 * ENNReal.ofReal (Cst * coupling η Q r) := by
        gcongr; exact h.residual_moment x
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), div_pow]
        rcases le_total 0 (Cst * coupling η Q r) with h0 | h0
        · rw [Real.sq_sqrt h0]; congr 1; ring
        · rw [ENNReal.ofReal_of_nonpos, Real.sqrt_eq_zero_of_nonpos h0]
          · simp
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h0

/-- `‖∫ 𝐞_r·G‖_{L²(μ)} ≤ r⁻¹ (C_* g_r)^{1/2} ∫ |G|`. -/
lemma eLpNorm_pairing_le (hC : Model.Continuous.Stmt) {μ : Measure Drift} [SFinite μ]
    {Q η Cst P r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (h : InductionAt μ Q η Cst P r) {G : Plane → Plane}
    (hG : Continuous G) :
    eLpNorm (fun b : Drift => ∫ x, ⟪residual η b r x, G x⟫) 2 μ ≤
      ENNReal.ofReal (√(Cst * coupling η Q r) / r) * ∫⁻ x, ‖G x‖ₑ := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine eLpNorm_integral_le (F := fun (b : Drift) x => ⟪residual η b r x, G x⟫) ?_
    (.of_forall fun x => ?_)
  · exact ((hC η r hη hr).2.1.inner (hG.comp continuous_snd)).stronglyMeasurable
  · calc _ ≤ ∫⁻ b : Drift, ‖G x‖ₑ ^ 2 * ‖residual η b r x‖ₑ ^ 2 ∂μ :=
          lintegral_mono fun b => by
            rw [← mul_pow]
            gcongr
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
              mul_comm]
            exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = ‖G x‖ₑ ^ 2 * ∫⁻ b : Drift, ‖residual η b r x‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul' _ _ (by finiteness)
      _ ≤ _ := by
          rw [mul_pow, mul_comm]
          gcongr
          exact lintegral_residual_sq_le hr h x

lemma stronglyMeasurable_pairing (hC : Model.Continuous.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    {G : Plane → Plane} (hG : Continuous G) :
    StronglyMeasurable fun b : Drift => ∫ x, ⟪residual η b r x, G x⟫ := by
  have h : StronglyMeasurable fun q : Drift × Plane => ⟪residual η q.1 r q.2, G q.2⟫ :=
    ((hC η r hη hr).2.1.inner (hG.comp continuous_snd)).stronglyMeasurable
  exact h.integral_prod_right'

/-- The variables `∫ 𝐞_r·G` are in `L²(μ)`. -/
lemma memLp_pairing (hC : Model.Continuous.Stmt) {μ : Measure Drift} [SFinite μ]
    {Q η Cst P r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (h : InductionAt μ Q η Cst P r) {G : Plane → Plane}
    (hG : Continuous G) (hG2 : Integrable G) :
    MemLp (fun b : Drift => ∫ x, ⟪residual η b r x, G x⟫) 2 μ := by
  have h1 : eLpNorm (fun b : Drift => ∫ x, ⟪residual η b r x, G x⟫) 2 μ < ∞ := by
    refine (eLpNorm_pairing_le hC hη hr h hG).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG2.2
  exact h1

end PlanarDrift.DensOctave
