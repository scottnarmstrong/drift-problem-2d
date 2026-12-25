module

public import PlanarDrift.Proofs.Bg.Harnack.Main
public import PlanarDrift.Proofs.Bg.Hoelder.SobolevW11
public import PlanarDrift.Proofs.Density.Disk.BoundedTest
public import PlanarDrift.Proofs.Closing.Background
public import PlanarDrift.Proofs.Bg.Basic.Disk

/-! The core of the target `Density.Truncation`, (10.4), §10.1: the maximum bound by
truncation for a bounded solution of `-∇·(w∇v) + F·∇v = f`. The inequality of Sobolev for `W^{1,1}`
in `L²` is enough: with `A = {v > m}` it gives `‖(v-m)₊‖_{L²} ≤ C ‖w⁻¹‖ ‖f‖ |A|`, and the levels are
iterated in place of the differential inequality for `Ψ`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensityDisk

open Spaces DirichletAux HarnackProof

/-- The inequality of Cauchy and Schwarz. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h1 := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have h2 : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  have e1 := norm_toLp_sq hf
  have e2 := norm_toLp_sq hg
  simp only [Real.norm_eq_abs, sq_abs] at e1 e2
  rw [h2] at h1
  rw [← e1, ← e2, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The integral over the points above a level of the square of a function in `L⁴`. -/
theorem setIntegral_sq_le {μ : Measure Plane} [IsFiniteMeasure μ] {A : Set Plane}
    (hA : NullMeasurableSet A μ) {g : Plane → ℝ} (hg : MemLp (fun x => g x ^ 2) 2 μ) :
    ∫ x, A.indicator (fun _ => (1 : ℝ)) x * g x ^ 2 ∂μ ≤ √(μ.real A) * √(∫ x, g x ^ 4 ∂μ) := by
  have m1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator₀ hA) 1 (.of_forall fun x => by
      by_cases hx : x ∈ A <;> simp [hx])
  have h := sq_integral_mul_le m1 hg
  have e : ∀ x, A.indicator (fun _ => (1 : ℝ)) x ^ 2 = A.indicator (fun _ => (1 : ℝ)) x :=
    fun x => by by_cases hx : x ∈ A <;> simp [hx]
  have e2 : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x => by ring
  simp only [e, e2, integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le h

/-- (10.4) in a bounded open set, with integrals. -/
theorem le_of_truncation {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hSob : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal Cs * eLpNorm p 1 (volume.restrict U))
    {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {w f v : Plane → ℝ}
    {p F : Plane → Plane} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hwm : AEStronglyMeasurable w (volume.restrict U))
    (hw : ∀ᵐ x ∂volume.restrict U, c₀ ≤ w x ∧ w x ≤ c₁) (hF : MemLp F 2 (volume.restrict U))
    (hdiv : ∀ φ, IsTest U φ → ∫ x in U, ⟪F x, ∇ φ x⟫ = 0)
    (hf : MemLp f 2 (volume.restrict U)) (hf4 : MemLp (fun x => f x ^ 2) 2 (volume.restrict U))
    (hv : IsH10 U v p) (hvb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, |v x| ≤ M)
    (heq : ∀ φ, IsTest U φ →
      ∫ x in U, (w x * ⟪p x, ∇ φ x⟫ + ⟪F x, p x⟫ * φ x) = ∫ x in U, f x * φ x) :
    ∀ᵐ x ∂volume.restrict U, v x ≤ 4 * (Cs ^ 2 *
      √(√(∫ x in U, f x ^ 4) * √(∫ x in U, (w x)⁻¹ ^ 4))) * √(volume.real U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hvb
  set μ := volume.restrict U with hμ
  have hvm : AEMeasurable v μ := hv.memLp.aestronglyMeasurable.aemeasurable
  have hA : ∀ m : ℝ, NullMeasurableSet {x | m < v x} μ := fun m =>
    nullMeasurableSet_lt aemeasurable_const hvm
  have hpos := hv.posPart hU
  have hwi : ∀ᵐ x ∂μ, |(w x)⁻¹| ≤ c₀⁻¹ := hw.mono fun x hx => by
    rw [abs_of_pos (inv_pos.2 (hc₀.trans_le hx.1))]
    exact inv_anti₀ hc₀ hx.1
  have hwim : AEStronglyMeasurable (fun x => (w x)⁻¹) μ := hwm.aemeasurable.inv.aestronglyMeasurable
  have hwi2 : MemLp (fun x => (w x)⁻¹ ^ 2) 2 μ :=
    MemLp.of_bound (hwim.pow 2) (c₀⁻¹ ^ 2) (hwi.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hwpm : MemLp (fun x => w x • p x) 2 μ := by
    refine hv.gradMemLp.of_le_mul (c := c₁) (hwm.smul hv.gradMemLp.aestronglyMeasurable) ?_
    filter_upwards [hw] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc₀.trans_le hx.1)]
    exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
  have hFp : Integrable (fun x => ⟪F x, p x⟫) μ := integrable_inner hF hv.gradMemLp
  set K := Cs ^ 2 * √(√(∫ x, f x ^ 4 ∂μ) * √(∫ x, (w x)⁻¹ ^ 4 ∂μ)) with hK
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have step : ∀ m m' : ℝ, 0 ≤ m → m < m' →
      (m' - m) * √(μ.real {x | m' < v x}) ≤ K * √(μ.real {x | m < v x}) ^ 2 := by
    intro m m' hm hmm
    have hT := isH10_above hU hb hpos (.of_forall fun x => le_max_right _ _) hm
    set T : Plane → ℝ := fun x => max (max (v x) 0 - m) 0 with hTdef
    set s := {x | m < max (v x) 0}.indicator ({x | 0 < v x}.indicator p) with hs
    set y := √(μ.real {x | m < v x}) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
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
    have hTb : ∀ᵐ x ∂μ, |T x| ≤ M := hM.mono fun x hx => by
      by_cases h : m < v x
      · rw [(hT1 x h).1, abs_of_pos (by linarith)]
        linarith [le_abs_self (v x)]
      · rw [(hT0 x h).1, abs_zero]
        exact (abs_nonneg _).trans hx
    have hTsm : MemLp (fun x => T x • s x) 2 μ := by
      refine hT.gradMemLp.of_le_mul (c := M)
        (hT.memLp.aestronglyMeasurable.smul hT.gradMemLp.aestronglyMeasurable) ?_
      filter_upwards [hTb] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    -- the drift does not contribute
    have hdrift : ∫ x, ⟪F x, p x⟫ * T x ∂μ = 0 := by
      have h1 := integral_inner_eq_zero hF hdiv
        (Bg.H10Mul.proof U hU T T s s M hT hT.toIsH1 hTb hTsm)
      have h2 : ∀ x, ⟪F x, T x • s x + T x • s x⟫ = 2 * (⟪F x, p x⟫ * T x) := fun x => by
        by_cases h : m < v x
        · rw [(hT1 x h).2, ← two_smul ℝ, inner_smul_right, inner_smul_right]
          ring
        · rw [(hT0 x h).1]
          simp
      simp only [h2, integral_const_mul] at h1
      linarith
    have hfT : Integrable (fun x => f x * T x) μ := hf.integrable_mul hT.memLp
    have hFT : Integrable (fun x => ⟪F x, p x⟫ * T x) μ :=
      hFp.mul_bdd hT.memLp.aestronglyMeasurable hTb
    have energy : ∫ x, w x * ‖s x‖ ^ 2 ∂μ = ∫ x, f x * T x ∂μ := by
      have h1 := eq_zero_of_bounded (a := fun x => ⟪F x, p x⟫ - f x) hwpm
        (hFp.sub (hf.integrable one_le_two)) (fun φ hφ => ?_) hT hTb
      · have h2 : ∀ x, ⟪w x • p x, s x⟫ + (⟪F x, p x⟫ - f x) * T x =
            w x * ‖s x‖ ^ 2 + ⟪F x, p x⟫ * T x - f x * T x := fun x => by
          by_cases h : m < v x
          · rw [(hT1 x h).2, real_inner_smul_left, real_inner_self_eq_norm_sq]
            ring
          · rw [(hT0 x h).1, (hT0 x h).2]
            simp
        have i0 : Integrable (fun x => w x * ‖s x‖ ^ 2) μ := by
          refine (integrable_inner hwpm hT.gradMemLp).congr (.of_forall fun x => ?_)
          by_cases h : m < v x
          · simp only [(hT1 x h).2, real_inner_smul_left, real_inner_self_eq_norm_sq]
          · simp [(hT0 x h).2]
        simp only [h2] at h1
        have i3 : Integrable (fun x => w x * ‖s x‖ ^ 2 + ⟪F x, p x⟫ * T x) μ := i0.add hFT
        rw [integral_sub i3 hfT, integral_add i0 hFT, hdrift] at h1
        linarith
      · have h3 := heq φ hφ
        have j1 : Integrable (fun x => w x * ⟪p x, ∇ φ x⟫) μ :=
          (integrable_inner hwpm (hφ.memLp_gradient 2 _)).congr (.of_forall fun x => by
            simp only [real_inner_smul_left])
        obtain ⟨B, hB⟩ := hφ.compact.exists_bound_of_continuous hφ.continuous
        have j2 : Integrable (fun x => ⟪F x, p x⟫ * φ x) μ :=
          hFp.mul_bdd hφ.continuous.aestronglyMeasurable (.of_forall hB)
        have j3 : Integrable (fun x => f x * φ x) μ := hf.integrable_mul (hφ.memLp 2 _)
        have h4 : ∀ x, ⟪w x • p x, ∇ φ x⟫ + (⟪F x, p x⟫ - f x) * φ x =
            (w x * ⟪p x, ∇ φ x⟫ + ⟪F x, p x⟫ * φ x) - f x * φ x := fun x => by
          rw [real_inner_smul_left]; ring
        have j4 : Integrable (fun x => w x * ⟪p x, ∇ φ x⟫ + ⟪F x, p x⟫ * φ x) μ := j1.add j2
        simp only [h4]
        rw [integral_sub j4 j3, h3, sub_self]
    set N := √(∫ x, T x ^ 2 ∂μ) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hN2 : N ^ 2 = ∫ x, T x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
    set E := ∫ x, w x * ‖s x‖ ^ 2 ∂μ with hE
    set X := ∫ x, ‖s x‖ ∂μ with hX
    have hX0 : 0 ≤ X := integral_nonneg fun x => norm_nonneg _
    have h1 : N ^ 2 ≤ (Cs * X) ^ 2 := by
      rw [hN2]
      have h := hSob U T s hU hT
      have i1 : Integrable s μ := hT.gradMemLp.integrable one_le_two
      have e : eLpNorm s 1 μ = ENNReal.ofReal X := by
        rw [hX, ofReal_integral_norm_eq_lintegral_enorm i1, eLpNorm_one_eq_lintegral_enorm i1.1]
      rw [e, ← ENNReal.ofReal_mul hCs] at h
      have h2 := pow_le_pow_left₀ zero_le h 2
      rw [sq_eLpNorm_two_eq_ofReal hT.memLp, ← ENNReal.ofReal_pow (mul_nonneg hCs hX0),
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    set I : Plane → ℝ := {x | m < v x}.indicator fun _ => (1 : ℝ) with hI
    have hIx : ∀ x, m < v x → I x = 1 := fun x hx => indicator_of_mem (by exact hx) _
    have hIm : AEStronglyMeasurable I μ := aestronglyMeasurable_const.indicator₀ (hA m)
    have hI1 : ∀ x, |I x| ≤ 1 := fun x => by
      by_cases hx : m < v x
      · rw [hIx x hx, abs_one]
      · rw [hI, indicator_of_notMem (by exact hx), abs_zero]; exact zero_le_one
    -- the energy bounds the integral of the gradient
    have h2 : X ^ 2 ≤ E * (y * √(∫ x, (w x)⁻¹ ^ 4 ∂μ) * y ^ 2) ^ (1 / 2 : ℝ) := by
      have hsw : ∀ᵐ x ∂μ, 0 < w x ∧ √(w x) ≤ √c₁ :=
        hw.mono fun x hx => ⟨hc₀.trans_le hx.1, Real.sqrt_le_sqrt hx.2⟩
      have m1 : MemLp (fun x => √(w x) * ‖s x‖) 2 μ := by
        refine hT.gradMemLp.norm.of_le_mul (c := √c₁)
          ((Real.continuous_sqrt.comp_aestronglyMeasurable hwm).mul
            hT.gradMemLp.aestronglyMeasurable.norm) ?_
        filter_upwards [hsw] with x hx
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
      have m2 : MemLp (fun x => I x * √((w x)⁻¹)) 2 μ :=
        MemLp.of_bound (hIm.mul (Real.continuous_sqrt.comp_aestronglyMeasurable hwim)) (√c₀⁻¹)
          (hwi.mono fun x hx => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hI1 x)).trans
              (Real.sqrt_le_sqrt ((le_abs_self _).trans hx)))
      have h3 := sq_integral_mul_le m1 m2
      have e1 : ∫ x, √(w x) * ‖s x‖ * (I x * √((w x)⁻¹)) ∂μ = X := by
        refine integral_congr_ae (hsw.mono fun x hx => ?_)
        by_cases h : m < v x
        · simp only [hIx x h, one_mul, Real.sqrt_inv]
          rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 hx.1).ne', one_mul]
        · simp [(hT0 x h).2]
      have e2 : ∫ x, (√(w x) * ‖s x‖) ^ 2 ∂μ = E :=
        integral_congr_ae (hsw.mono fun x hx => by simp only [mul_pow, Real.sq_sqrt hx.1.le])
      have hII : ∀ x, I x * I x = I x := fun x => by
        by_cases hx : m < v x
        · rw [hIx x hx, one_mul]
        · rw [hI, indicator_of_notMem (by exact hx), zero_mul]
      have e3 : ∫ x, (I x * √((w x)⁻¹)) ^ 2 ∂μ = ∫ x, I x * (I x * (w x)⁻¹) ∂μ :=
        integral_congr_ae (hsw.mono fun x hx => by
          simp only [mul_pow, Real.sq_sqrt (inv_pos.2 hx.1).le]
          ring)
      rw [e1, e2, e3] at h3
      have hE0 : 0 ≤ E := by
        rw [← e2]; exact integral_nonneg fun x => sq_nonneg _
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hE0)
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have mI : MemLp I 2 μ := MemLp.of_bound hIm 1 (.of_forall hI1)
      have mIw : MemLp (fun x => I x * (w x)⁻¹) 2 μ :=
        MemLp.of_bound (hIm.mul hwim) c₀⁻¹ (hwi.mono fun x hx => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hI1 x)).trans hx)
      have h4 := sq_integral_mul_le mI mIw
      have e4 : ∫ x, I x ^ 2 ∂μ = y ^ 2 := by
        simp only [sq, hII]
        rw [← sq, hy, Real.sq_sqrt measureReal_nonneg, hI, integral_indicator₀ (hA m),
          setIntegral_const, smul_eq_mul, mul_one]
      have e5 : ∫ x, (I x * (w x)⁻¹) ^ 2 ∂μ ≤ y * √(∫ x, (w x)⁻¹ ^ 4 ∂μ) := by
        have h5 := setIntegral_sq_le (hA m) hwi2
        refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) h5
        simp only [mul_pow]
        rw [sq (I x), hII]
      rw [e4] at h4
      refine h4.trans ?_
      rw [mul_comm (y ^ 2)]
      exact mul_le_mul_of_nonneg_right e5 (sq_nonneg _)
    -- the right side
    have h3 : E ^ 2 ≤ N ^ 2 * (y * √(∫ x, f x ^ 4 ∂μ)) := by
      rw [energy, hN2]
      have mIf : MemLp (fun x => I x * f x) 2 μ :=
        hf.of_le_mul (c := 1) (hIm.mul hf.aestronglyMeasurable) (.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hI1 x) (norm_nonneg _))
      have h5 := sq_integral_mul_le hT.memLp mIf
      have e1 : ∫ x, T x * (I x * f x) ∂μ = ∫ x, f x * T x ∂μ :=
        integral_congr_ae (.of_forall fun x => by
          by_cases h : m < v x
          · simp only [hIx x h]; ring
          · simp [(hT0 x h).1])
      rw [e1] at h5
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun x => sq_nonneg _))
      refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_)))
        (setIntegral_sq_le (hA m) hf4)
      by_cases h : m < v x
      · simp only [← hI, hIx x h]; ring
      · simp [hI, indicator_of_notMem (show x ∉ {x | m < v x} from h)]
    set W := √(∫ x, (w x)⁻¹ ^ 4 ∂μ) with hW
    set Φ := √(∫ x, f x ^ 4 ∂μ) with hΦ
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have hΦ0 : 0 ≤ Φ := Real.sqrt_nonneg _
    have h4 : N ≤ K * y ^ 2 := by
      have hyW : 0 ≤ y * W * y ^ 2 := mul_nonneg (mul_nonneg hy0 hW0) (sq_nonneg _)
      have hKy : 0 ≤ K * y ^ 2 := mul_nonneg hK0 (sq_nonneg _)
      have hCs4 : 0 ≤ Cs ^ 4 := pow_nonneg hCs 4
      have hNN : N ^ 4 ≤ N ^ 2 * (Cs ^ 4 * (Φ * W) * y ^ 4) := by
        have a1 : (y * W * y ^ 2) ^ (1 / 2 : ℝ) = √(y * W * y ^ 2) := (Real.sqrt_eq_rpow _).symm
        rw [a1] at h2
        have a2 : √(y * W * y ^ 2) ^ 2 = y * W * y ^ 2 := Real.sq_sqrt hyW
        calc N ^ 4 = (N ^ 2) ^ 2 := by ring
          _ ≤ ((Cs * X) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = Cs ^ 4 * (X ^ 2) ^ 2 := by ring
          _ ≤ Cs ^ 4 * (E * √(y * W * y ^ 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h2 2) hCs4
          _ = Cs ^ 4 * (E ^ 2 * (y * W * y ^ 2)) := by rw [mul_pow, a2]
          _ ≤ Cs ^ 4 * (N ^ 2 * (y * Φ) * (y * W * y ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hyW) hCs4
          _ = _ := by ring
      rcases hN0.eq_or_lt with h | h
      · rw [← h]; exact hKy
      · have h5 : N ^ 2 ≤ Cs ^ 4 * (Φ * W) * y ^ 4 := by
          refine le_of_mul_le_mul_left ?_ (pow_pos h 2)
          calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
            _ ≤ _ := hNN
        refine le_of_sq_le_sq ?_ hKy
        rw [hK, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hΦ0 hW0)]
        exact h5.trans (le_of_eq (by ring))
    refine le_trans ?_ h4
    have hmm0 : 0 ≤ m' - m := by linarith
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sq_nonneg _)
      hT.memLp.integrable_sq ((m' - m) ^ 2))
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (sq_nonneg _)
    have hx' : m' < v x := hx
    change (m' - m) ^ 2 ≤ T x ^ 2
    rw [(hT1 x (hmm.trans hx')).1]
    exact pow_le_pow_left₀ hmm0 (by linarith) 2
  -- the iteration
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, v x ≤ 4 * K * √(volume.real U) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 := stampacchia (y := fun m => √(μ.real {x | m < v x})) (L := K)
      (Y := √(volume.real U)) (M := 4 * K * √(volume.real U) + 1 / ((n : ℝ) + 1))
      (fun m => Real.sqrt_nonneg _) hK0 (add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg zero_le_four hK0) (Real.sqrt_nonneg _)) hn)
      (Real.sqrt_le_sqrt ((measureReal_mono (subset_univ _)).trans (le_of_eq (by
        rw [hμ, measureReal_restrict_apply_univ])))) step
      (fun m m' h => Real.sqrt_le_sqrt (measureReal_mono fun x hx => lt_of_le_of_lt h hx))
      (by linarith)
    have h2 := le_antisymm (Real.sqrt_eq_zero'.1 h1) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at h2
    rw [ae_iff]
    simpa only [not_le] using h2
  filter_upwards [ae_all_iff.2 hall] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).trans (by linarith)

end PlanarDrift.DensityDisk
