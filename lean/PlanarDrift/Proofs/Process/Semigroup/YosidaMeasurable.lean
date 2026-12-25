module

public import MarkovProcess.Feller.Resolvent

/-! Measurability in a parameter of the semigroup of a positive resolvent on `C₀`: the approximation
of Yosida is a power series in the resolvents. Used for `Bg.C0Resolvent.Stmt` (`b.c0resolvent`). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology MarkovProcess MarkovProcess.Semigroup
open scoped ENNReal NNReal ZeroAtInfty Nat

namespace PlanarDrift.Semigroup

/-- The exponential of a bounded operator, at a vector, is a power series. -/
private theorem hasSum_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • t ^ n • (A ^ n) v) (NormedSpace.exp (t • A) v) := by
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ E v)).congr_fun fun n => ?_
  rw [smul_pow]
  rfl

/-- The approximation of Yosida at a vector is a power series. -/
private theorem hasSum_yosidaOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (R : ContractiveResolvent E) (μ : PositiveShift) (t : ℝ≥0) (v : E) :
    HasSum (fun n : ℕ => (n ! : ℝ)⁻¹ • (t : ℝ) ^ n • (R.yosidaGenerator μ ^ n) v)
      (R.yosidaOperator μ t v) := hasSum_exp_clm _ _ v

variable {Θ X : Type*} [MeasurableSpace Θ] [MetricSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- The semigroup of `Res ϑ` depends measurably on the parameter, the time and the point. -/
theorem measurable_generatedSemigroup (Res : Θ → PositiveC0ContractiveResolvent X)
    (κ : PositiveShift → Kernel (Θ × X) X) (hκ : ∀ μ, IsMarkovKernel (κ μ))
    (hRes : ∀ ϑ (μ : PositiveShift) (f : C₀(X, ℝ)) (x : X),
      (Res ϑ).operator μ f x = (μ : ℝ)⁻¹ * ∫ y, f y ∂(κ μ (ϑ, x))) (f : C₀(X, ℝ)) :
    Measurable fun p : (Θ × ℝ≥0) × X =>
      (Res p.1.1).toContractiveResolvent.generatedSemigroup p.1.2 f p.2 := by
  have hgen : ∀ (μ : PositiveShift) (g : Θ → C₀(X, ℝ)), Measurable (fun p : Θ × X => g p.1 p.2) →
      Measurable fun p : Θ × X =>
        (Res p.1).toContractiveResolvent.yosidaGenerator μ (g p.1) p.2 := by
    intro μ g hg
    have h1 : Measurable fun p : Θ × X => ∫ y, g p.1 y ∂(κ μ p) :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κ μ)
        (f := fun q : (Θ × X) × X => g q.1.1 q.2)
        (hg.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable).measurable
    have h2 : (fun p : Θ × X => (Res p.1).toContractiveResolvent.yosidaGenerator μ (g p.1) p.2) =
        fun p => (μ : ℝ) * ((μ : ℝ) * ((μ : ℝ)⁻¹ * ∫ y, g p.1 y ∂(κ μ p)) - g p.1 p.2) :=
      funext fun p => by rw [← hRes p.1 μ (g p.1) p.2]; rfl
    rw [h2]
    exact (((h1.const_mul _).const_mul _).sub hg).const_mul _
  have hpow : ∀ (μ : PositiveShift) (n : ℕ), Measurable fun p : Θ × X =>
      ((Res p.1).toContractiveResolvent.yosidaGenerator μ ^ n) f p.2 := by
    intro μ n
    induction n with
    | zero => exact f.continuous.measurable.comp measurable_snd
    | succ n ih =>
      simp only [pow_succ']
      exact hgen μ (fun ϑ => ((Res ϑ).toContractiveResolvent.yosidaGenerator μ ^ n) f) ih
  have hyos : ∀ μ : PositiveShift, Measurable fun p : (Θ × ℝ≥0) × X =>
      (Res p.1.1).toContractiveResolvent.yosidaOperator μ p.1.2 f p.2 := by
    intro μ
    refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (p : (Θ × ℝ≥0) × X) =>
      ∑ n ∈ Finset.range N, (n ! : ℝ)⁻¹ * ((p.1.2 : ℝ) ^ n *
        ((Res p.1.1).toContractiveResolvent.yosidaGenerator μ ^ n) f p.2)) ?_ ?_
    · refine fun N => Finset.measurable_fun_sum _ fun n _ => ?_
      have h := (hpow μ n).comp (measurable_fst.fst.prodMk measurable_snd :
        Measurable fun p : (Θ × ℝ≥0) × X => (p.1.1, p.2))
      exact ((measurable_fst.snd.coe_nnreal_real.pow_const n).mul h).const_mul _
    · refine tendsto_pi_nhds.2 fun p => HasSum.tendsto_sum_nat ?_
      refine ((hasSum_yosidaOperator (Res p.1.1).toContractiveResolvent μ p.1.2 f).mapL
        (c0EvalCLM p.2)).congr_fun fun n => ?_
      rw [map_smul, map_smul, c0EvalCLM_apply, smul_eq_mul, smul_eq_mul]
  refine measurable_of_tendsto_metrizable (fun n => hyos (naturalShift n)) ?_
  refine tendsto_pi_nhds.2 fun p => ?_
  exact ((c0EvalCLM p.2).continuous.tendsto _).comp
    ((Res p.1.1).toContractiveResolvent.tendsto_yosidaOperator_naturalShift_apply p.1.2 f)

/-- The kernels of the semigroup of `Res ϑ` as one kernel. -/
theorem measurable_kernelSemigroup (Res : Θ → PositiveC0ContractiveResolvent X)
    (κ : PositiveShift → Kernel (Θ × X) X) (hκ : ∀ μ, IsMarkovKernel (κ μ))
    (hRes : ∀ ϑ (μ : PositiveShift) (f : C₀(X, ℝ)) (x : X),
      (Res ϑ).operator μ f x = (μ : ℝ)⁻¹ * ∫ y, f y ∂(κ μ (ϑ, x))) :
    Measurable fun p : (Θ × ℝ≥0) × X => (Res p.1.1).kernelSemigroup p.1.2 p.2 := by
  have hfin : ∀ p : (Θ × ℝ≥0) × X, IsFiniteMeasure ((Res p.1.1).kernelSemigroup p.1.2 p.2) :=
    fun p => ⟨((Res p.1.1).kernelSemigroup.measure_univ_le_one _ _).trans_lt ENNReal.one_lt_top⟩
  refine measurable_measure_of_measurable_integral_compactlySupported _ fun f => ?_
  let g : C₀(X, ℝ) := PositiveC0OperatorMeasure.compactlySupportedToC0LinearMap f
  have h := measurable_generatedSemigroup Res κ hκ hRes g
  simp only [← PositiveC0ContractiveResolvent.integral_kernelSemigroup] at h
  exact h

end PlanarDrift.Semigroup
