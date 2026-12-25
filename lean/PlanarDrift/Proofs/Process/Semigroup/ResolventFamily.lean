module

public import MarkovProcess.Feller.Resolvent

/-! Markov kernels `R_r`, `r > 0`, on a locally compact space which satisfy the resolvent equation
`R_r = (s/r)² R_s + (1-(s/r)²) R_s R_r`, `s ≤ r`, as a resolvent on `C₀` in the sense of the library
MarkovProcess: `G_μ = μ⁻¹ R_{1/√μ}`. The commutation follows from the equation, by a geometric
series. Used for `Bg.C0Resolvent.Stmt`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology MarkovProcess MarkovProcess.Semigroup
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift.Semigroup

/-- If `A - B = c B A` and `|c B| < 1`, then `A = (1 - c B)⁻¹ B` commutes with `B`. -/
private theorem commute_of_resolvent {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    [CompleteSpace 𝒜] {A B : 𝒜} {c : ℝ} (hc : ‖c • B‖ < 1) (h : A - B = c • (B * A)) :
    Commute A B := by
  have h1 : (Units.oneSub (c • B) hc : 𝒜) * A = B := by
    rw [Units.val_oneSub, sub_mul, one_mul, smul_mul_assoc, ← h, sub_sub_cancel]
  have h2 : Commute (Units.oneSub (c • B) hc : 𝒜) B := by
    rw [Units.val_oneSub]
    exact (Commute.one_left B).sub_left ((Commute.refl B).smul_left c)
  have h3 : A = ↑(Units.oneSub (c • B) hc)⁻¹ * B := by
    rw [Units.eq_inv_mul_iff_mul_eq, h1]
  rw [h3]
  exact h2.units_inv_left.mul_left (Commute.refl B)

private theorem commute_clm_of_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A B : E →L[ℝ] E} {c : ℝ} (hc : ‖c • B‖ < 1)
    (h : A - B = c • (B.comp A)) : A.comp B = B.comp A :=
  (commute_of_resolvent hc h).eq

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The kernel `κ` maps `C₀(X)` into itself. -/
@[expose] def KernelC0 (κ : Kernel X X) : Prop :=
  ∀ f : C₀(X, ℝ), Continuous (fun x => ∫ y, f y ∂(κ x)) ∧
    Tendsto (fun x => ∫ y, f y ∂(κ x)) (cocompact X) (𝓝 0)

theorem integrable_c0 (μ : Measure X) [IsFiniteMeasure μ] (f : C₀(X, ℝ)) :
    Integrable (fun y => f y) μ := f.toBCF.integrable μ

/-- The operator of a Markov kernel on `C₀(X)`. -/
@[expose] noncomputable def kernelOp (κ : Kernel X X) (hκ : IsMarkovKernel κ) (h : KernelC0 κ) :
    C₀(X, ℝ) →L[ℝ] C₀(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨⟨fun x => ∫ y, f y ∂(κ x), (h f).1⟩, (h f).2⟩
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun x =>
        integral_add (integrable_c0 (κ x) f) (integrable_c0 (κ x) g)
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun x =>
        integral_const_mul c (fun y => f y) }
    1 fun f => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x => ?_
      have := f.toBCF.norm_integral_le_norm (κ x)
      rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this

theorem norm_kernelOp_le (κ : Kernel X X) (hκ : IsMarkovKernel κ) (h : KernelC0 κ) :
    ‖kernelOp κ hκ h‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The radius `1/√μ` which belongs to the shift `μ`. -/
@[expose] noncomputable def radius (μ : PositiveShift) : ℝ := (√(μ : ℝ))⁻¹

theorem radius_pos (μ : PositiveShift) : 0 < radius μ := inv_pos.2 (Real.sqrt_pos.2 μ.2)

theorem radius_sq (μ : PositiveShift) : radius μ ^ 2 = (μ : ℝ)⁻¹ := by
  rw [radius, inv_pow, Real.sq_sqrt (le_of_lt μ.2)]

variable (κ : ℝ → Kernel X X) (hκ : ∀ r, 0 < r → IsMarkovKernel (κ r))
  (hC0 : ∀ r, 0 < r → KernelC0 (κ r))

/-- `G_μ = μ⁻¹ R_{1/√μ}`. -/
@[expose] noncomputable def shiftOp (μ : PositiveShift) : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ) :=
  (μ : ℝ)⁻¹ • kernelOp (κ (radius μ)) (hκ _ (radius_pos μ)) (hC0 _ (radius_pos μ))

theorem shiftOp_apply (μ : PositiveShift) (f : C₀(X, ℝ)) (x : X) :
    shiftOp κ hκ hC0 μ f x = (μ : ℝ)⁻¹ * ∫ y, f y ∂(κ (radius μ) x) := rfl

theorem norm_shiftOp_le (μ : PositiveShift) : ‖shiftOp κ hκ hC0 μ‖ ≤ (μ : ℝ)⁻¹ := by
  have hμ : 0 ≤ (μ : ℝ)⁻¹ := inv_nonneg.2 (le_of_lt μ.2)
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg hμ]
  exact mul_le_of_le_one_right hμ (norm_kernelOp_le _ _ _)

section Equation

variable (heq : ∀ r s, 0 < s → s ≤ r → ∀ x, κ r x = ENNReal.ofReal (s ^ 2 / r ^ 2) • κ s x +
  ENNReal.ofReal (1 - s ^ 2 / r ^ 2) • (κ s x).bind fun y => κ r y)

include heq

/-- The resolvent identity in the order which the equation gives. -/
private theorem shiftOp_sub {α β : PositiveShift} (hαβ : (α : ℝ) ≤ β) :
    shiftOp κ hκ hC0 α - shiftOp κ hκ hC0 β =
      ((β : ℝ) - α) • ((shiftOp κ hκ hC0 β).comp (shiftOp κ hκ hC0 α)) := by
  have hα : (0 : ℝ) < α := α.2
  have hβ : (0 : ℝ) < β := β.2
  ext f x
  change shiftOp κ hκ hC0 α f x - shiftOp κ hκ hC0 β f x =
    ((β : ℝ) - α) * shiftOp κ hκ hC0 β (shiftOp κ hκ hC0 α f) x
  simp only [shiftOp_apply, integral_const_mul]
  have hle : radius β ≤ radius α :=
    inv_anti₀ (Real.sqrt_pos.2 hα) (Real.sqrt_le_sqrt hαβ)
  have hq : radius β ^ 2 / radius α ^ 2 = (α : ℝ) / β := by
    rw [radius_sq, radius_sq]; field_simp
  have h := heq _ _ (radius_pos β) hle x
  rw [hq] at h
  have := hκ _ (radius_pos α)
  have := hκ _ (radius_pos β)
  have h1 : (α : ℝ) / β ≤ 1 := (div_le_one hβ).2 hαβ
  have hbind : ((κ (radius β) x).bind fun y => κ (radius α) y) =
      (κ (radius α) ∘ₖ κ (radius β)) x := (Kernel.comp_apply _ _ _).symm
  have hint : ∫ y, f y ∂(κ (radius α) x) = (α : ℝ) / β * ∫ y, f y ∂(κ (radius β) x) +
      (1 - (α : ℝ) / β) * ∫ y, ∫ z, f z ∂(κ (radius α) y) ∂(κ (radius β) x) := by
    conv_lhs => rw [h, hbind]
    rw [integral_add_measure ((integrable_c0 _ f).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_c0 _ f).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, Kernel.integral_comp (integrable_c0 _ f),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
    rfl
  rw [hint]
  field_simp
  ring

private theorem shiftOp_commute [CompleteSpace C₀(X, ℝ)] {α β : PositiveShift}
    (hαβ : (α : ℝ) ≤ β) : (shiftOp κ hκ hC0 α).comp (shiftOp κ hκ hC0 β) =
      (shiftOp κ hκ hC0 β).comp (shiftOp κ hκ hC0 α) := by
  have hα : (0 : ℝ) < α := α.2
  have hβ : (0 : ℝ) < β := β.2
  refine commute_clm_of_resolvent (c := (β : ℝ) - α) ?_ (shiftOp_sub κ hκ hC0 heq hαβ)
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans_lt ?_
  rw [Real.norm_of_nonneg (sub_nonneg.2 hαβ)]
  calc ((β : ℝ) - α) * ‖shiftOp κ hκ hC0 β‖ ≤ ((β : ℝ) - α) * (β : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_shiftOp_le κ hκ hC0 β) (sub_nonneg.2 hαβ)
    _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hβ]
        linarith

/-- The resolvent identity. -/
theorem shiftOp_identity [CompleteSpace C₀(X, ℝ)] (α β : PositiveShift) :
    shiftOp κ hκ hC0 α - shiftOp κ hκ hC0 β =
      ((β : ℝ) - α) • ((shiftOp κ hκ hC0 α).comp (shiftOp κ hκ hC0 β)) := by
  rcases le_total (α : ℝ) β with h | h
  · rw [shiftOp_sub κ hκ hC0 heq h, shiftOp_commute κ hκ hC0 heq h]
  · rw [← neg_sub (shiftOp κ hκ hC0 β), shiftOp_sub κ hκ hC0 heq h,
      ← neg_sub (α : ℝ) β]
    exact (neg_smul ((α : ℝ) - β) ((shiftOp κ hκ hC0 α).comp (shiftOp κ hκ hC0 β))).symm

/-- The kernels `R_r` as a positive resolvent on `C₀(X)`. -/
@[expose] noncomputable def positiveResolvent [CompleteSpace C₀(X, ℝ)]
    (hlim : ∀ f : C₀(X, ℝ), TendstoUniformly (fun r x => ∫ y, f y ∂(κ r x)) f (𝓝[>] 0)) :
    PositiveC0ContractiveResolvent X where
  operator := shiftOp κ hκ hC0
  resolvent_identity := shiftOp_identity κ hκ hC0 heq
  opNorm_le_inv := norm_shiftOp_le κ hκ hC0
  denseRange := fun α => by
    have hrange : ∀ (r : ℝ) (hr : 0 < r) (f : C₀(X, ℝ)),
        kernelOp (κ r) (hκ r hr) (hC0 r hr) f ∈ range (shiftOp κ hκ hC0 α) := by
      intro r hr f
      let β : PositiveShift := ⟨(r ^ 2)⁻¹, inv_pos.2 (by positivity)⟩
      have hβ : radius β = r := by
        change (√((r ^ 2)⁻¹))⁻¹ = r
        rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq hr.le]
      have h1 : kernelOp (κ r) (hκ r hr) (hC0 r hr) f = shiftOp κ hκ hC0 β ((β : ℝ) • f) := by
        ext x
        rw [map_smul]
        change ∫ y, f y ∂(κ r x) = (β : ℝ) * shiftOp κ hκ hC0 β f x
        rw [shiftOp_apply, hβ, mul_inv_cancel_left₀ (ne_of_gt β.2)]
      refine ⟨(β : ℝ) • f - ((β : ℝ) - α) • shiftOp κ hκ hC0 β ((β : ℝ) • f), ?_⟩
      have h2 := DFunLike.congr_fun (shiftOp_identity κ hκ hC0 heq α β) ((β : ℝ) • f)
      change shiftOp κ hκ hC0 α ((β : ℝ) • f) - shiftOp κ hκ hC0 β ((β : ℝ) • f) =
        ((β : ℝ) - α) • shiftOp κ hκ hC0 α (shiftOp κ hκ hC0 β ((β : ℝ) • f)) at h2
      rw [map_sub, map_smul _ ((β : ℝ) - α), ← h2, h1]
      abel
    intro f
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h := (Metric.tendstoUniformly_iff.1 (hlim f) (ε / 2) (half_pos hε)).and
      self_mem_nhdsWithin
    obtain ⟨r, hr, hr0⟩ := h.exists
    refine ⟨_, hrange r hr0 f, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => (hr x).le
  isPositive := fun μ f hf x => by
    change 0 ≤ (μ : ℝ)⁻¹ * ∫ y, f y ∂(κ (radius μ) x)
    exact mul_nonneg (inv_nonneg.2 (le_of_lt μ.2)) (integral_nonneg hf)

end Equation

end PlanarDrift.Semigroup
