module

public import PlanarDrift.Proofs.Model.SetupExchange
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Model.Covariance
import PlanarDrift.Proofs.Bg.Mean.Cells

/-! The assembly of Lemma 3.2, §5.2, from (5.6), (5.8) and the
invariance of the law under `ℤ²`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `∫ e^{-a|x|} dx < ∞`. -/
private theorem lintegral_exp_ne_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(a * ‖x‖))) ≠ ∞ := by
  have h1 : Integrable (fun x : Plane => (1 + ‖x‖) ^ (-3 : ℝ)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  set K := 6 / a ^ 3 * Real.exp a
  have h2 (x : Plane) : Real.exp (-(a * ‖x‖)) ≤ K * (1 + ‖x‖) ^ (-3 : ℝ) := by
    have h0 := norm_nonneg x
    have h3 := Real.pow_div_factorial_le_exp (x := a * (1 + ‖x‖)) (by positivity) 3
    have h4 : (1 + ‖x‖) ^ (-3 : ℝ) = ((1 + ‖x‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    have h5 : Real.exp (a * (1 + ‖x‖)) = Real.exp a * Real.exp (a * ‖x‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [h5] at h3
    rw [h4, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6, mul_pow, div_le_iff₀ (by norm_num)] at h3
    have h7 : 0 < a ^ 3 := by positivity
    rw [one_mul]
    calc (1 + ‖x‖) ^ 3 = (a ^ 3 * (1 + ‖x‖) ^ 3) / a ^ 3 := by field_simp
      _ ≤ (Real.exp a * Real.exp (a * ‖x‖) * 6) / a ^ 3 := by gcongr
      _ = K * Real.exp (a * ‖x‖) := by simp only [K]; ring
  refine ne_top_of_le_ne_top (h1.const_mul K).lintegral_lt_top.ne ?_
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2 x)

theorem enorm_apply_le (v : Plane) (i : Fin 2) : ‖v i‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v i)

private theorem integral_coord {f : Plane → Plane} (hf : Integrable f) (i : Fin 2) :
    (∫ x, f x) i = ∫ x, f x i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

/-- The bound of (5.8) is integrable over `[0,1)² × ℝ²`. -/
private theorem finite_of_decay {G : Plane → Plane → ℝ≥0∞} {C c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ x x', G x x' ≤ ENNReal.ofReal (C * Real.exp (-(c * (dist x x' - 1) / r)))) :
    ∫⁻ x in unitCell, ∫⁻ x', G x x' ≠ ∞ := by
  set K := ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(c / r * ‖x‖)))
  have hK : K ≠ ∞ := lintegral_exp_ne_top (by positivity)
  set L := ENNReal.ofReal (|C| * Real.exp (c / r))
  have h1 (x x' : Plane) : ENNReal.ofReal (C * Real.exp (-(c * (dist x x' - 1) / r))) ≤
      L * ENNReal.ofReal (Real.exp (-(c / r * ‖x - x'‖))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add, dist_eq_norm,
      show c / r + -(c / r * ‖x - x'‖) = -(c * (‖x - x'‖ - 1) / r) by ring]
    gcongr
    exact le_abs_self _
  have h2 (x : Plane) : ∫⁻ x', ENNReal.ofReal (Real.exp (-(c / r * ‖x - x'‖))) = K :=
    lintegral_sub_left_eq_self (fun x : Plane => ENNReal.ofReal (Real.exp (-(c / r * ‖x‖)))) x
  refine ne_top_of_le_ne_top (b := L * K * volume unitCell) ?_ ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
      (by simp [BgMean.volume_unitCell])
  · rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    refine (lintegral_mono fun x' => (h x x').trans (h1 x x')).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]

/-- Functions `D₁`, `D₂` of the drift and of points which are covariant under shifts have
covariances which are invariant under `ℤ²`. -/
private theorem cov_shift {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {D : Drift → Plane × Plane → Plane} (hD : Measurable (Function.uncurry D))
    (hs : ∀ b z x y, D (Drift.shift z b) (x, y) = D b (x + z, y + z)) (i j : Fin 2)
    (k : Fin 2 → ℤ) (x y x' y' : Plane) :
    cov[fun b => D b (x + latticePoint k, y + latticePoint k) i,
      fun b => D b (x' + latticePoint k, y' + latticePoint k) j; μ] =
    cov[fun b => D b (x, y) i, fun b => D b (x', y') j; μ] := by
  have hi (i : Fin 2) (q : Plane × Plane) : Measurable fun b : Drift => D b q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hD.comp measurable_prodMk_right)
  have h := covariance_map_fun (μ := μ) (hi i (x, y)).aestronglyMeasurable
    (hi j (x', y')).aestronglyMeasurable
    (Drift.continuous_shift (latticePoint k)).measurable.aemeasurable
  rw [hμ.stationary k] at h
  simp only [hs] at h
  exact h.symm

/-- (5.7) for the two components of a field on pairs of points. -/
private theorem cov_exchange_drift (hE : Bg.MeanExchange.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) {D : Drift → Plane × Plane → Plane}
    (hD : Measurable (Function.uncurry D))
    (hs : ∀ b z x y, D (Drift.shift z b) (x, y) = D b (x + z, y + z)) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (ha : ∀ b x, ∫⁻ y, ‖D b (x, y)‖ₑ ≤ A) (hb : ∀ b y, ∫⁻ x, ‖D b (x, y)‖ₑ ≤ A) {C c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (i j : Fin 2)
    (hd : ∀ x x', ∫⁻ y, ∫⁻ y', ‖cov[fun b => D b (x, y) i, fun b => D b (x', y') j; μ]‖ₑ ≤
      ENNReal.ofReal (C * Real.exp (-(c * (dist x x' - 1) / r)))) :
    Integrable (fun q : Plane × Plane => cov[fun b => ∫ x, D b (x, q.2) i,
      fun b => ∫ x, D b (x, q.2 + q.1) j; μ]) (volume.prod (volume.restrict unitCell)) ∧
    ∫ z, ∫ y in unitCell, cov[fun b => ∫ x, D b (x, y) i, fun b => ∫ x, D b (x, y + z) j; μ] =
      ∫ z, ∫ x in unitCell, cov[fun b => ∫ y, D b (x, y) i,
        fun b => ∫ y, D b (x + z, y) j; μ] := by
  have mc (i : Fin 2) : Measurable (Function.uncurry fun b q => D b q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hD
  exact cov_exchange hE (mc i) (mc j) hA
    (fun b x => (lintegral_mono fun y => enorm_apply_le _ i).trans (ha b x))
    (fun b x => (lintegral_mono fun y => enorm_apply_le _ j).trans (ha b x))
    (fun b y => (lintegral_mono fun x => enorm_apply_le _ i).trans (hb b y))
    (fun b y => (lintegral_mono fun x => enorm_apply_le _ j).trans (hb b y))
    (cov_shift hμ hD hs i j) (finite_of_decay hc hr hd)

/-- §5.2 for any field `D` on pairs of points with the marginals `F` and `η⁻¹ E`. -/
private theorem covIntegral_marginals (hE : Bg.MeanExchange.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) {D : Drift → Plane × Plane → Plane}
    (hD : Measurable (Function.uncurry D))
    (hs : ∀ b z x y, D (Drift.shift z b) (x, y) = D b (x + z, y + z)) {A : ℝ≥0∞} (hA : A ≠ ∞)
    {F E : Drift → Plane → Plane} {η : ℝ}
    (ha : ∀ b x, ∫⁻ y, ‖D b (x, y)‖ₑ ≤ A ∧ ∫ y, D b (x, y) = F b x)
    (hb : ∀ b y, ∫⁻ x, ‖D b (x, y)‖ₑ ≤ A ∧ η • ∫ x, D b (x, y) = E b y) {C c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hd : ∀ i j x x', ∫⁻ y, ∫⁻ y', ‖cov[fun b => D b (x, y) i, fun b => D b (x', y') j; μ]‖ₑ ≤
      ENNReal.ofReal (C * Real.exp (-(c * (dist x x' - 1) / r)))) :
    CovIntegrable μ E ∧ ∀ i j, covIntegral μ E i j = η ^ 2 * covIntegral μ F i j := by
  have mb (b : Drift) : Measurable (D b) := hD.of_uncurry_left
  have eF (b : Drift) (x : Plane) (i : Fin 2) : F b x i = ∫ y, D b (x, y) i := by
    have h : Integrable fun y => D b (x, y) :=
      ⟨((mb b).comp measurable_prodMk_left).aestronglyMeasurable, (ha b x).1.trans_lt hA.lt_top⟩
    rw [← (ha b x).2, integral_coord h]
  have eE (b : Drift) (y : Plane) (i : Fin 2) : E b y i = η * ∫ x, D b (x, y) i := by
    have h : Integrable fun x => D b (x, y) :=
      ⟨((mb b).comp measurable_prodMk_right).aestronglyMeasurable, (hb b y).1.trans_lt hA.lt_top⟩
    rw [← (hb b y).2, PiLp.smul_apply, smul_eq_mul, integral_coord h]
  have key (i j : Fin 2) := cov_exchange_drift hE hμ hD hs hA (fun b x => (ha b x).1)
    (fun b y => (hb b y).1) hc hr i j (hd i j)
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [eE, covariance_const_mul_left, covariance_const_mul_right]
    exact ((key i j).1.const_mul η).const_mul η
  · simp only [covIntegral, eE, eF, covariance_const_mul_left, covariance_const_mul_right,
      integral_const_mul]
    rw [(key i j).2]
    ring

/-- **Lemma 3.2**, §3.1. -/
theorem Covariance.proof_of (hE : Bg.MeanExchange.Stmt) (hM : Covariance.Marginals.Stmt)
    (hD : Covariance.Decay.Stmt) (hR : Running.Stmt) : Covariance.Stmt := by
  intro μ _ Q η r hμ hη hr
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  obtain ⟨C', c, hc, hdec⟩ := hD (η * r)
  have h := covIntegral_marginals hE hμ (D := fun b q => metDrift η b r q.1 q.2) hm
    (fun b => (hC b).2.2) (A := 1 + ENNReal.ofReal C) (by finiteness)
    (F := fun b => resolventMean η b r b) (E := fun b => residual η b r) (η := η)
    (fun b x => ⟨((hC b).1 x).1.trans le_self_add, ((hC b).1 x).2⟩)
    (fun b y => ⟨((hC b).2.1 y).1.trans le_add_self, ((hC b).2.1 y).2⟩) hc hr
    (fun i j => hdec μ Q η r hμ hη hr le_rfl i j)
  refine ⟨h.1, fun i j => ?_⟩
  rw [h.2, (hR μ Q η r hμ hη hr).2.1 i j]
  split_ifs <;> ring

end PlanarDrift
