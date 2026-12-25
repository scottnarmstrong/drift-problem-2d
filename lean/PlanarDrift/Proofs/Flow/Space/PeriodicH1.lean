module

public import PlanarDrift.Defs.FlowSpace
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Flow.Space.PeriodicConv

/-! For `Flow.Torus` (`b.s7.torus`, §7.3): the convolution of the kernel of `(t-Δ)⁻¹` with a
periodic function `f` of mean zero is in `H¹` of the square of side three, which contains a period,
with a norm bounded by the norm of `f`, uniformly in `0 < t ≤ 2`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowSpace

/-! ### Limits in `H¹` -/

private theorem tendsto_integral_mul {μ : Measure Plane} {v : ℕ → Plane → ℝ} {w ψ : Plane → ℝ}
    (hv : ∀ n, MemLp (v n) 2 μ) (hw : MemLp w 2 μ) (hψ : MemLp ψ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => v n x - w x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, v n x * ψ x ∂μ) atTop (𝓝 (∫ x, w x * ψ x ∂μ)) := by
  refine tendsto_integral_of_L1' _
    (.of_forall fun n => (hv n).integrable_mul hψ) ?_
  have h1 := ENNReal.Tendsto.mul_const (b := eLpNorm ψ 2 μ) h (.inr hψ.eLpNorm_ne_top)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have e : ((fun x => v n x * ψ x) - fun x => w x * ψ x) = (fun x => v n x - w x) • ψ := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul, sub_mul]
  change eLpNorm ((fun x => v n x * ψ x) - fun x => w x * ψ x) 1 μ ≤ _
  rw [e]
  exact eLpNorm_smul_le_mul_eLpNorm ((hv n).sub hw).aestronglyMeasurable hψ.aestronglyMeasurable

/-- A limit in `L²` of functions and gradients. -/
theorem isH1_of_tendsto {U : Set Plane} {v : ℕ → Plane → ℝ} {G : ℕ → Plane → Plane}
    {w : Plane → ℝ} {F : Plane → Plane} (hv : ∀ n, IsH1 U (v n) (G n))
    (hw : MemLp w 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (h1 : Tendsto (fun n => eLpNorm (fun x => v n x - w x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => G n x - F x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    IsH1 U w F := by
  refine ⟨hw, hF, fun φ hφ i => ?_⟩
  have m1 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict U) :=
    (LocalSpace.continuous_partial hφ i).memLp_of_hasCompactSupport
      (LocalSpace.hasCompactSupport_partial hφ i)
  have m2 : MemLp φ 2 (volume.restrict U) :=
    hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact
  have h3 : Tendsto (fun n => eLpNorm (fun x => G n x i - F x i) 2 (volume.restrict U)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine eLpNorm_mono ((LocalSpace.memLp_coord (hv n).gradMemLp i).sub
      (LocalSpace.memLp_coord hF i)).aestronglyMeasurable fun x => ?_
    exact PiLp.norm_apply_le (G n x - F x) i
  have t1 := tendsto_integral_mul (fun n => (hv n).memLp) hw m1 h1
  have t2 := (tendsto_integral_mul (fun n => LocalSpace.memLp_coord (hv n).gradMemLp i)
    (LocalSpace.memLp_coord hF i) m2 h3).neg
  refine tendsto_nhds_unique t1 (t2.congr fun n => ((hv n).weakGrad φ hφ i).symm)

/-! ### Cells which cover the square of side three -/

/-- The sixteen lattice points of `{-2,-1,0,1}²`. -/
@[expose] def near (k : Fin 2 → Fin 4) : Fin 2 → ℤ := fun i => ((k i : ℕ) : ℤ) - 2

theorem near_injective : Function.Injective near := fun k k' h => funext fun i => by
  have := congrFun h i
  simp only [near] at this
  exact Fin.ext (by omega)

theorem exists_near {x : Plane} (hx : x ∈ openSquare 0 3) {j : Fin 2 → ℤ}
    (hj : ∀ i, (j i : ℝ) ≤ x i ∧ x i < j i + 1) : ∃ k, near k = j := by
  have h (i : Fin 2) : -2 ≤ j i ∧ j i ≤ 1 := by
    have h1 := abs_lt.1 (hx i)
    simp only [PiLp.zero_apply, sub_zero] at h1
    have h2 := hj i
    constructor
    · have : (-3 : ℝ) < j i := by linarith [h1.1, h2.2]
      have : (-3 : ℤ) < j i := by exact_mod_cast this
      omega
    · have : (j i : ℝ) < 2 := by linarith [h1.2, h2.1]
      have : j i < 2 := by exact_mod_cast this
      omega
  refine ⟨fun i => ⟨(j i + 2).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  have := h i
  simp only [near]
  omega

theorem square_subset_iUnion : openSquare 0 3 ⊆ ⋃ k, BgMean.cellAt (near k) := fun x hx => by
  obtain ⟨k, hk⟩ := exists_near hx (j := fun i => ⌊x i⌋) fun i =>
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  exact mem_iUnion.2 ⟨k, BgMean.mem_cellAt.2 fun i => by rw [hk]⟩

theorem lintegral_cellAt (g : Plane → ℝ≥0∞) (n : Fin 2 → ℤ) :
    ∫⁻ x in BgMean.cellAt n, g x = ∫⁻ x in unitCell, g (x + latticePoint n) := by
  have h := (measurePreserving_add_right volume (latticePoint n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight (latticePoint n)).measurableEmbedding g (BgMean.cellAt n)
  rw [BgMean.preimage_add_cellAt] at h
  exact h.symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
/-- The norm on the square of side three of a periodic function. -/
theorem eLpNorm_square_le {g : Plane → E} (hg : Measurable g) (hp : IsPer g) :
    eLpNorm g 2 (volume.restrict (openSquare 0 3)) ≤ 4 * cellNorm g := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rw [cellNorm, mul_pow, Spaces.eLpNorm_two_sq hg.aestronglyMeasurable,
    Spaces.eLpNorm_two_sq hg.aestronglyMeasurable]
  calc _ ≤ ∫⁻ x in ⋃ k, BgMean.cellAt (near k), ‖g x‖ₑ ^ 2 :=
        lintegral_mono_set square_subset_iUnion
    _ ≤ ∑' k, ∫⁻ x in BgMean.cellAt (near k), ‖g x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑' _ : Fin 2 → Fin 4, ∫⁻ x in unitCell, ‖g x‖ₑ ^ 2 := by
        refine tsum_congr fun k => ?_
        rw [lintegral_cellAt]
        exact lintegral_congr fun x => by rw [hp x]
    _ = _ := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        norm_num

/-! ### The convolution is in `H¹` -/

variable {f : Plane → ℝ}

/-- The truncation at the height `n`. -/
private noncomputable def trunc (f : Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  {x | |f x| ≤ n}.indicator f

private theorem trunc_abs_le (f : Plane → ℝ) (n : ℕ) (x : Plane) : |trunc f n x| ≤ n := by
  by_cases h : x ∈ {x | |f x| ≤ n}
  · rw [trunc, indicator_of_mem h]; exact h
  · rw [trunc, indicator_of_notMem h, abs_zero]; positivity

private theorem perL2_trunc (h : PerL2 f) (n : ℕ) : PerL2 (trunc f n) := by
  have hm : Measurable (trunc f n) :=
    h.meas.indicator (measurableSet_le (continuous_abs.measurable.comp h.meas) measurable_const)
  refine ⟨hm, fun x k => ?_, ?_⟩
  · have e := h.per x k
    simp only [trunc, indicator, mem_ofPred_eq, e]
  · exact (MemLp.of_bound hm.aestronglyMeasurable (n : ℝ)
      (.of_forall (trunc_abs_le f n))).eLpNorm_ne_top

private theorem tendsto_trunc (h : PerL2 f) :
    Tendsto (fun n => cellNorm fun x => trunc f n x + -1 * f x) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable fun x => trunc f n x + -1 * f x :=
    (perL2_trunc h n).meas.add (h.meas.const_mul _)
  have h1 : Tendsto (fun n => ∫⁻ x in unitCell, ‖trunc f n x + -1 * f x‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ _ in unitCell, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ ^ 2)
      (fun n => (hm n).enorm.pow_const 2) (fun n => .of_forall fun x => ?_)
      h.lintegral_sq_ne_top (.of_forall fun x => ?_)
    · refine pow_le_pow_left' ?_ 2
      by_cases hx : x ∈ {x | |f x| ≤ n}
      · rw [trunc, indicator_of_mem hx]; simp
      · rw [trunc, indicator_of_notMem hx]; simp
    · obtain ⟨N, hN⟩ := exists_nat_ge |f x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ {x | |f x| ≤ n} := hN.trans (by exact_mod_cast hn)
      rw [trunc, indicator_of_mem hx]; simp
  rw [lintegral_zero] at h1
  have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, ← Spaces.eLpNorm_two_sq (hm n).aestronglyMeasurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [cellNorm]

private theorem tendsto_cv_trunc (h : PerL2 f) {K : Plane → E} (hK : Measurable K)
    (hKi : Integrable K) : Tendsto (fun n => eLpNorm (fun x => cv K (trunc f n) x - cv K f x) 2
      (volume.restrict (openSquare 0 3))) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := 4 * ∫⁻ z, ‖K z‖ₑ) (tendsto_trunc h)
    (.inr (ENNReal.mul_ne_top (by norm_num) hKi.hasFiniteIntegral.ne))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have hd := (perL2_trunc h n).add (h.const_mul (-1))
  have e := ae_cv_add hK hKi (perL2_trunc h n) h (-1)
  have e' : (fun x => cv K (trunc f n) x - cv K f x) =ᵐ[volume]
      cv K fun x => trunc f n x + -1 * f x := by
    filter_upwards [e] with x hx
    rw [hx, neg_one_smul, sub_eq_add_neg]
  rw [eLpNorm_congr_ae (ae_restrict_of_ae e')]
  refine (eLpNorm_square_le (measurable_cv hK hd.meas) (isPer_cv K hd.per)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (cellNorm_cv_le hK hd) _

theorem memLp_cv {K : Plane → E} (hK : Measurable K) (hKi : Integrable K) (h : PerL2 f) :
    MemLp (cv K f) 2 (volume.restrict (openSquare 0 3)) :=
  lt_of_le_of_lt ((eLpNorm_square_le (measurable_cv hK h.meas) (isPer_cv K h.per)).trans
    (mul_le_mul_right (cellNorm_cv_le hK h) _)) (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hKi.hasFiniteIntegral.ne h.fin)).lt_top

theorem isH1_cv {t : ℝ} (ht : 0 < t) (h : PerL2 f) :
    IsH1 (openSquare 0 3) (cv (yukawa t) f) (cv (∇ (yukawa t)) f) := by
  have mt := Res.measurable_yukawa t
  have it := Kernels.integrable_yukawa ht
  have mg := measurable_gradient (yukawa t)
  have ig := Kernels.integrable_gradient_yukawa ht
  refine isH1_of_tendsto (v := fun n => cv (yukawa t) (trunc f n))
    (G := fun n => cv (∇ (yukawa t)) (trunc f n)) (fun n => ?_) (memLp_cv mt it h)
    (memLp_cv mg ig h) (tendsto_cv_trunc h mt it) (tendsto_cv_trunc h mg ig)
  have hm := (perL2_trunc h n).meas.aestronglyMeasurable (μ := (volume : Measure Plane))
  have hb : ∀ᵐ x, |trunc f n x| ≤ n := .of_forall (trunc_abs_le f n)
  have e : cv (yukawa t) (trunc f n) = fun x => ∫ y, yukawa t (x - y) * trunc f n y :=
    funext fun x => integral_congr_ae (.of_forall fun y => mul_comm _ _)
  have e2 : cv (∇ (yukawa t)) (trunc f n) = ∇ (cv (yukawa t) (trunc f n)) := by
    rw [e]
    exact funext fun x => (Kernels.gradient_yukawa_conv ht hm hb x).symm
  rw [e2, e]
  exact LocalSpace.isH1_of_contDiff (Kernels.contDiff_yukawa_conv ht hm hb) 0 3

theorem cellNorm_add_mul_le {g : Plane → ℝ} {c : ℝ} (hc : |c| ≤ 1) :
    cellNorm (fun x => f x + c * g x) ≤ cellNorm f + cellNorm g := by
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  refine (eLpNorm_const_smul_le (c := c)).trans (mul_le_of_le_one_left zero_le ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hc

/-- The bound in `H¹`, uniform in `t`. -/
theorem exists_h1_bound : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f : Plane → ℝ), 0 < t → t ≤ 2 →
    PerL2 f → ∫ x in unitCell, f x = 0 → ∃ p, IsH1 (openSquare 0 3) (cv (yukawa t) f) p ∧
      h1Norm (openSquare 0 3) (cv (yukawa t) f) p ≤ ENNReal.ofReal C * cellNorm f := by
  obtain ⟨C, hC, H⟩ := exists_uniform_bound
  refine ⟨4 * (1 + Real.pi / 2) * (1 + C), by positivity, fun t f ht ht2 h h0 => ?_⟩
  have m1 := Res.measurable_yukawa 1
  have i1 := Kernels.integrable_yukawa one_pos
  have mg := measurable_gradient (yukawa 1)
  have ig := Kernels.integrable_gradient_yukawa one_pos
  have hT := h.cv (Res.measurable_yukawa t) (Kernels.integrable_yukawa ht)
  have hW := h.add (hT.const_mul (1 - t))
  have e := cv_resolvent one_pos ht h
  have hWn : cellNorm (fun x => f x + (1 - t) * cv (yukawa t) f x) ≤
      ENNReal.ofReal (1 + C) * cellNorm f := by
    refine (cellNorm_add_mul_le (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (by linarith), ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add le_rfl (H t f ht ht2 h h0)
  generalize (fun x => f x + (1 - t) * cv (yukawa t) f x) = W at *
  refine ⟨cv (∇ (yukawa 1)) W, (isH1_cv one_pos hW).congr_ae
    (ae_restrict_of_ae e.symm) .rfl, ?_⟩
  have hg : ∫⁻ z, ‖∇ (yukawa 1) z‖ₑ ≤ ENNReal.ofReal (Real.pi / 2) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm ig]
    refine ENNReal.ofReal_le_ofReal ((Kernels.integral_norm_gradient_yukawa_le one_pos).trans ?_)
    simp
  have b1 := (eLpNorm_square_le (measurable_cv m1 hW.meas) (isPer_cv _ hW.per)).trans
    (mul_le_mul_right (cellNorm_cv_le m1 hW) _)
  have b2 := (eLpNorm_square_le (measurable_cv mg hW.meas) (isPer_cv _ hW.per)).trans
    (mul_le_mul_right ((cellNorm_cv_le mg hW).trans (mul_le_mul_left hg _)) _)
  rw [Res.lintegral_yukawa one_pos, inv_one, ENNReal.ofReal_one, one_mul] at b1
  rw [h1Norm, eLpNorm_congr_ae (ae_restrict_of_ae e)]
  calc _ ≤ 4 * cellNorm W + 4 * (ENNReal.ofReal (Real.pi / 2) * cellNorm W) := add_le_add b1 b2
    _ = ENNReal.ofReal (4 * (1 + Real.pi / 2)) * cellNorm W := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (4 * (1 + Real.pi / 2)) * (ENNReal.ofReal (1 + C) * cellNorm f) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end PlanarDrift.FlowSpace
