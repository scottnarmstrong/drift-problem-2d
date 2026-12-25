module

public import PlanarDrift.Proofs.Flow.Space.PeriodicH1
public import PlanarDrift.Statements.Flow.Space
public import Mathlib.MeasureTheory.Function.Floor

/-! `Flow.Torus.Stmt` (`b.s7.torus`, §7.3). The sum of the translates of `G * u` is the
convolution of `G` with the periodic function `∑ u(· + n)`; without its mean it is bounded by the
contraction of `(1-Δ)⁻¹` on the functions with mean zero. This replaces the inequality of Poincaré
in the sketch of the statement. The difference is treated with the resolvent identity. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowSpace

variable {u : Plane → ℝ}

/-! ### The sum of the translates -/

private noncomputable def red (x : Plane) : Plane := x - latticePoint fun i => ⌊x i⌋

/-- The sum of the translates of a function which vanishes outside the square of side three. -/
noncomputable def perd (u : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ k, u (red x + latticePoint (near k))

private theorem measurable_red : Measurable red := by
  refine measurable_id.sub ?_
  have h : Measurable fun x : Plane => fun i : Fin 2 => ((⌊x i⌋ : ℤ) : ℝ) :=
    Measurable.of_eval fun i => (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (by fun_prop : Measurable fun x : Plane => x i))
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

private theorem measurable_perd (h : Measurable u) : Measurable (perd u) :=
  Finset.measurable_fun_sum _ fun _ _ => h.comp (measurable_red.add_const _)

private theorem red_add (x : Plane) (n : Fin 2 → ℤ) : red (x + latticePoint n) = red x := by
  ext i
  simp only [red, latticePoint, PiLp.sub_apply, PiLp.add_apply, Int.floor_add_intCast,
    Int.cast_add]
  ring

private theorem isPer_perd (u : Plane → ℝ) : IsPer (perd u) := fun x n => by
  simp only [perd, red_add]

private theorem red_of_mem {x : Plane} (hx : x ∈ unitCell) : red x = x := by
  have h : (fun i => ⌊x i⌋) = (0 : Fin 2 → ℤ) := funext fun i => Int.floor_eq_zero_iff.2 (hx i)
  rw [red, h]
  ext i
  simp [latticePoint]

/-- The sum which defines `perd` has only finitely many terms that are not zero. -/
theorem hasSum_perd (h0 : ∀ x ∉ openSquare 0 3, u x = 0) (x : Plane) :
    HasSum (fun n : Fin 2 → ℤ => u (x + latticePoint n)) (perd u x) := by
  set g : (Fin 2 → Fin 4) → Fin 2 → ℤ := fun k i => near k i - ⌊x i⌋ with hg
  have hinj : Function.Injective g := fun k k' h => near_injective (funext fun i => by
    have := congrFun h i
    simp only [hg] at this
    omega)
  refine (hinj.hasSum_iff fun n hn => ?_).1 ?_
  · by_contra hne
    have hx : x + latticePoint n ∈ openSquare 0 3 := by
      by_contra h
      exact hne (h0 _ h)
    obtain ⟨k, hk⟩ := exists_near hx (j := fun i => n i + ⌊x i⌋) fun i => by
      simp only [latticePoint, PiLp.add_apply, Int.cast_add]
      constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
    exact hn ⟨k, funext fun i => by simp only [hg, hk]; ring⟩
  · have e : (fun n : Fin 2 → ℤ => u (x + latticePoint n)) ∘ g =
        fun k => u (red x + latticePoint (near k)) := by
      funext k
      rw [Function.comp_apply]
      congr 1
      ext i
      simp only [red, hg, latticePoint, PiLp.add_apply, PiLp.sub_apply, Int.cast_sub]
      ring
    rw [e]
    exact hasSum_fintype _

private theorem cellNorm_perd_le (hu : Measurable u) :
    cellNorm (perd u) ≤ 16 * eLpNorm u 2 volume := by
  have e : cellNorm (perd u) =
      eLpNorm (∑ k, fun x => u (x + latticePoint (near k))) 2 (volume.restrict unitCell) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' BgMean.measurableSet_unitCell).2
      (.of_forall fun x hx => ?_))
    simp only [perd, red_of_mem hx, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  have h (k : Fin 2 → Fin 4) : eLpNorm (fun x => u (x + latticePoint (near k))) 2
      (volume.restrict unitCell) ≤ eLpNorm u 2 volume := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
    exact eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
      (measurePreserving_add_right volume (latticePoint (near k)))
  refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- The periodic sum of a function in `L²` is in `L²` of the cell. -/
theorem perL2_perd (hu : Measurable u) (h2 : MemLp u 2 volume) : PerL2 (perd u) :=
  ⟨measurable_perd hu, isPer_perd u, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) h2.eLpNorm_ne_top) (cellNorm_perd_le hu)⟩

/-- A function in `L²` which vanishes outside the square of side three is integrable. -/
theorem integrable_of_square (h2 : MemLp u 2 volume)
    (h0 : ∀ x ∉ openSquare 0 3, u x = 0) : Integrable u := by
  have := LocalSpace.isFiniteMeasure_restrict 0 3
  have h : IntegrableOn u (openSquare 0 3) := (h2.restrict _).integrable one_le_two
  exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra h'
    exact hx (h0 x h')).1 h

private theorem integral_perd (h2 : MemLp u 2 volume) (h0 : ∀ x ∉ openSquare 0 3, u x = 0) :
    ∫ x in unitCell, perd u x = ∫ x, u x := by
  have hi := integrable_of_square h2 h0
  have hk (k : Fin 2 → Fin 4) : Integrable (fun x => u (x + latticePoint (near k)))
      (volume.restrict unitCell) := (hi.comp_add_right _).integrableOn
  have e : ∫ x in unitCell, perd u x =
      ∫ x in unitCell, ∑ k, u (x + latticePoint (near k)) := by
    refine setIntegral_congr_fun BgMean.measurableSet_unitCell fun x hx => ?_
    simp only [perd, red_of_mem hx]
  rw [e, integral_finsetSum _ fun k _ => hk k]
  simp only [← BgMean.setIntegral_cellAt_eq]
  rw [← integral_iUnion_fintype (s := fun k => BgMean.cellAt (near k))
    (fun k => BgMean.measurableSet_cellAt _)
    (fun k k' h => BgMean.pairwise_disjoint_cellAt fun h' => h (near_injective h'))
    fun k => hi.integrableOn]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    h0 x fun h => hx (square_subset_iUnion h)

/-- The series of the translates of `K * u`. -/
private theorem hasSum_translates {K : Plane → ℝ} (hK : Measurable K) (hKi : Integrable K)
    (hu : Measurable u) (h2 : MemLp u 2 volume) (h0 : ∀ x ∉ openSquare 0 3, u x = 0) :
    ∀ᵐ x, HasSum (fun n : Fin 2 → ℤ => ∫ y, K (x + latticePoint n - y) * u y)
      (cv K (perd u) x) := by
  have ha : Measurable fun x => |u x| := continuous_abs.measurable.comp hu
  have ha2 : MemLp (fun x => |u x|) 2 volume := h2.abs
  have ha0 : ∀ x ∉ openSquare 0 3, |u x| = 0 := fun x hx => by rw [h0 x hx, abs_zero]
  have hP := perL2_perd ha ha2
  filter_upwards [ae_lcv_lt_top hK.enorm hP.meas.enorm (fun x k => by rw [hP.per x k])
    hKi.hasFiniteIntegral.ne hP.lintegral_sq_ne_top] with x hx
  set F : (Fin 2 → ℤ) → Plane → ℝ := fun n y => K (x - y) * u (y + latticePoint n) with hF
  have hKx : Measurable fun y => K (x - y) := hK.comp (measurable_const.sub measurable_id)
  have hFm (n) : Measurable (F n) := hKx.mul (hu.comp (measurable_id.add_const _))
  have e (n) : ∫ y, K (x + latticePoint n - y) * u y = ∫ y, F n y := by
    rw [← integral_add_right_eq_self _ (latticePoint n)]
    exact integral_congr_ae (.of_forall fun y => by simp only [hF, add_sub_add_right_eq_sub])
  have hs : ∑' n, ∫⁻ y, ‖F n y‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum fun n => (hFm n).enorm.aemeasurable]
    refine ne_of_eq_of_ne (lintegral_congr fun y => ?_) hx.ne
    simp only [hF, enorm_mul]
    rw [ENNReal.tsum_mul_left]
    congr 1
    have h4 := hasSum_perd ha0 y
    rw [← h4.tsum_eq, Real.enorm_of_nonneg (tsum_nonneg fun n => abs_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg _) h4.summable]
    exact tsum_congr fun n => by rw [← ofReal_norm, Real.norm_eq_abs]
  have hsum : Summable fun n => ∫ y, F n y := by
    have h5 := ENNReal.summable_toReal hs
    refine Summable.of_norm_bounded h5 fun n => ?_
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs n)
      (enorm_integral_le_lintegral_enorm _)
  simp only [e]
  have h6 := integral_tsum (fun n => (hFm n).aestronglyMeasurable) hs
  have h7 : cv K (perd u) x = ∑' n, ∫ y, F n y := by
    rw [← h6, cv]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hF, smul_eq_mul]
    rw [((hasSum_perd h0 y).mul_left (K (x - y))).tsum_eq, mul_comm]
  rw [h7]
  exact hsum.hasSum

/-- The convolution of the Yukawa kernel with a constant. -/
theorem cv_const {t : ℝ} (ht : 0 < t) (m : ℝ) (x : Plane) :
    cv (yukawa t) (fun _ => m) x = m * t⁻¹ := by
  rw [cv, integral_smul, integral_sub_left_eq_self (yukawa t) volume x,
    Kernels.integral_yukawa ht, smul_eq_mul]

/-- The function `P k` of the statement as a convolution with a function of mean zero. -/
private theorem series_eq {σ k : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hu : Measurable u)
    (h2 : MemLp u 2 volume) (h0 : ∀ x ∉ openSquare 0 3, u x = 0) :
    ∀ᵐ x, HasSum (fun n : Fin 2 → ℤ =>
        ∫ y, σ⁻¹ * yukawa ((k ^ 2)⁻¹ / σ) (x + latticePoint n - y) * u y)
      (σ⁻¹ * cv (yukawa ((k ^ 2)⁻¹ / σ)) (fun x => perd u x + -1 * ∫ y, u y) x +
        k ^ 2 * ∫ y, u y) := by
  have ht : 0 < (k ^ 2)⁻¹ / σ := by positivity
  have mt := Res.measurable_yukawa ((k ^ 2)⁻¹ / σ)
  have it := Kernels.integrable_yukawa ht
  filter_upwards [hasSum_translates mt it hu h2 h0,
    ae_cv_add mt it (perL2_perd hu h2) (perL2_const (∫ y, u y)) (-1)] with x h1 h3
  rw [h3, cv_const ht, smul_eq_mul]
  have e : σ⁻¹ * (cv (yukawa ((k ^ 2)⁻¹ / σ)) (perd u) x +
      -1 * ((∫ y, u y) * ((k ^ 2)⁻¹ / σ)⁻¹)) + k ^ 2 * ∫ y, u y =
      σ⁻¹ * cv (yukawa ((k ^ 2)⁻¹ / σ)) (perd u) x := by
    field_simp
    ring
  rw [e]
  refine (h1.mul_left σ⁻¹).congr_fun fun n => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => mul_assoc _ _ _)

/-- The sum of the translates of `u` minus the integral of `u`: it is periodic, has mean zero in
the cell, and its norm is bounded by that of `u`. -/
theorem centred_facts (hu : Measurable u) (h2 : MemLp u 2 volume)
    (h0 : ∀ x ∉ openSquare 0 3, u x = 0) :
    PerL2 (fun x => perd u x + -1 * ∫ y, u y) ∧
    ∫ x in unitCell, (perd u x + -1 * ∫ y, u y) = 0 ∧
    cellNorm (fun x => perd u x + -1 * ∫ y, u y) ≤ ENNReal.ofReal 32 * eLpNorm u 2 volume := by
  have hP := perL2_perd hu h2
  have hm := integral_perd h2 h0
  refine ⟨hP.add ((perL2_const (∫ y, u y)).const_mul (-1)), ?_, ?_⟩
  · rw [integral_add hP.integrableOn (integrable_const _), hm]
    simp
  · refine (cellNorm_add_mul_le (g := fun _ => ∫ y, u y) (by simp)).trans ?_
    have h3 : cellNorm (fun _ : Plane => ∫ y, u y) ≤ cellNorm (perd u) := by
      rw [cellNorm, eLpNorm_const _ two_ne_zero (NeZero.ne _), measure_univ, ENNReal.one_rpow,
        mul_one, ← hm]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm hP.meas.aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    refine (add_le_add le_rfl h3).trans ((add_le_add (cellNorm_perd_le hu)
      (cellNorm_perd_le hu)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_ofNat, ← add_mul]
    norm_num

/-- The norm of `H¹(U)` of a multiple of a function. -/
theorem h1Norm_smul_le (U : Set Plane) (f : Plane → ℝ) (p : Plane → Plane) {c A : ℝ}
    (hc : |c| ≤ A) : h1Norm U (c • f) (c • p) ≤ ENNReal.ofReal A * h1Norm U f p := by
  have hc' : ‖c‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hc
  rw [h1Norm, h1Norm, mul_add]
  exact add_le_add (eLpNorm_const_smul_le.trans (mul_le_mul_left hc' _))
    (eLpNorm_const_smul_le.trans (mul_le_mul_left hc' _))

/-- The statement for measurable functions. -/
private theorem torus_measurable : ∃ C : ℝ, ∀ (σ K K' : ℝ) (u : Plane → ℝ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → Measurable u →
    MemLp u 2 volume → (∀ x ∉ openSquare 0 3, u x = 0) →
    ∀ P : ℝ → Plane → ℝ, (∀ (k : ℝ) (x : Plane), P k x =
      (∑' n : Fin 2 → ℤ, ∫ y, σ⁻¹ * yukawa ((k ^ 2)⁻¹ / σ) (x + latticePoint n - y) * u y) -
        k ^ 2 * ∫ y, u y) →
    (∀ᵐ x, Summable fun n : Fin 2 → ℤ =>
      ∫ y, σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (x + latticePoint n - y) * u y) ∧
    ∃ p p' : Plane → Plane, IsH1 (openSquare 0 3) (P K) p ∧ IsH1 (openSquare 0 3) (P K') p' ∧
      h1Norm (openSquare 0 3) (P K) p ≤ ENNReal.ofReal C * eLpNorm u 2 volume ∧
      h1Norm (openSquare 0 3) (fun x => P K' x - P K x) (fun x => p' x - p x) ≤
        ENNReal.ofReal (C * (K ^ 2)⁻¹) * eLpNorm u 2 volume := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_uniform_bound
  obtain ⟨C₂, hC₂, H₂⟩ := exists_h1_bound
  refine ⟨4 * C₂ * C₁ * 32, fun σ K K' u hσ hK hKK hu h2 h0 P hP => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have hσi : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith [hσ.1]
  obtain ⟨hf, hf0, hfn⟩ := centred_facts hu h2 h0
  have hPe (k : ℝ) (hk : 0 < k) : P k =ᵐ[volume]
      σ⁻¹ • cv (yukawa ((k ^ 2)⁻¹ / σ)) (fun x => perd u x + -1 * ∫ y, u y) := by
    filter_upwards [series_eq hσ0 hk hu h2 h0] with x hx
    rw [hP, hx.tsum_eq, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]
  refine ⟨(series_eq hσ0 hK0 hu h2 h0).mono fun x hx => hx.summable, ?_⟩
  generalize (fun x => perd u x + -1 * ∫ y, u y) = f at *
  have htt (k : ℝ) (hk : 1 ≤ k) : 0 < (k ^ 2)⁻¹ / σ ∧ (k ^ 2)⁻¹ / σ ≤ 2 := by
    have hk0 : 0 < k := by linarith
    refine ⟨by positivity, ?_⟩
    have h1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
    rw [div_eq_mul_inv]
    exact (mul_le_mul h1 hσi (by positivity) zero_le_one).trans_eq (one_mul _)
  obtain ⟨t1, t2⟩ := htt K hK
  obtain ⟨t1', t2'⟩ := htt K' (hK.trans hKK)
  have hdiff : |(K ^ 2)⁻¹ / σ - (K' ^ 2)⁻¹ / σ| ≤ 2 * (K ^ 2)⁻¹ := by
    have h1 : (K' ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    have h3 : 0 ≤ (K' ^ 2)⁻¹ := by positivity
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hσ0.le), div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul (by linarith) hσi (by positivity) (by positivity)
  set t := (K ^ 2)⁻¹ / σ with ht
  set t' := (K' ^ 2)⁻¹ / σ with ht'
  obtain ⟨q, hq, hqn⟩ := H₂ t f t1 t2 hf hf0
  obtain ⟨q', hq', -⟩ := H₂ t' f t1' t2' hf hf0
  have mt' := Res.measurable_yukawa t'
  have it' := Kernels.integrable_yukawa t1'
  have hg := hf.cv mt' it'
  have hg0 : ∫ x in unitCell, cv (yukawa t') f x = 0 := by
    rw [integral_cv mt' it' hf, hf0, mul_zero]
  have hgn := H₁ t' f t1' t2' hf hf0
  obtain ⟨r, hr, hrn⟩ := H₂ t _ t1 t2 hg hg0
  have hp : IsH1 (openSquare 0 3) (P K) (σ⁻¹ • q) :=
    (hq.const_smul σ⁻¹).congr_ae (ae_restrict_of_ae (hPe K hK0).symm) .rfl
  have hp' : IsH1 (openSquare 0 3) (P K') (σ⁻¹ • q') :=
    (hq'.const_smul σ⁻¹).congr_ae (ae_restrict_of_ae (hPe K' hK0').symm) .rfl
  refine ⟨σ⁻¹ • q, σ⁻¹ • q', hp, hp', ?_, ?_⟩
  · rw [h1Norm, eLpNorm_congr_ae (ae_restrict_of_ae (hPe K hK0))]
    refine (h1Norm_smul_le _ _ q (A := 2) (by rwa [abs_of_pos (by positivity)])).trans ?_
    calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C₂ * (ENNReal.ofReal 32 * eLpNorm u 2 volume)) :=
          mul_le_mul_right (hqn.trans (mul_le_mul_right hfn _)) _
      _ = ENNReal.ofReal (2 * (C₂ * 32)) * eLpNorm u 2 volume := by
          rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul hC₂.le, mul_assoc, mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          nlinarith [mul_le_mul_of_nonneg_left hC₁ hC₂.le]
  · have eD : (fun x => P K' x - P K x) =ᵐ[volume] (σ⁻¹ * (t - t')) •
        cv (yukawa t) (cv (yukawa t') f) := by
      filter_upwards [hPe K hK0, hPe K' hK0', cv_resolvent t1 t1' hf,
        ae_cv_add (Res.measurable_yukawa t) (Kernels.integrable_yukawa t1) hf hg (t - t')]
        with x a b c d
      rw [a, b, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, c, d]
      simp only [smul_eq_mul]
      ring
    have hD1 : IsH1 (openSquare 0 3) (fun x => P K' x - P K x)
        (fun x => (σ⁻¹ • q') x - (σ⁻¹ • q) x) := hp'.sub hp
    have hD2 : IsH1 (openSquare 0 3) (fun x => P K' x - P K x) ((σ⁻¹ * (t - t')) • r) :=
      (hr.const_smul _).congr_ae (ae_restrict_of_ae eD.symm) .rfl
    have eG := Bg.WeakGradUnique.proof _ (LocalSpace.isOpen_square 0 3) _ _ _ hD1 hD2
    rw [h1Norm, eLpNorm_congr_ae eG, eLpNorm_congr_ae (ae_restrict_of_ae eD)]
    have hc : |σ⁻¹ * (t - t')| ≤ 2 * (2 * (K ^ 2)⁻¹) := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hσ0)]
      exact mul_le_mul hσi hdiff (abs_nonneg _) two_pos.le
    refine (h1Norm_smul_le _ _ r hc).trans ?_
    calc _ ≤ ENNReal.ofReal (2 * (2 * (K ^ 2)⁻¹)) * (ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ *
            (ENNReal.ofReal 32 * eLpNorm u 2 volume))) :=
          mul_le_mul_right (hrn.trans (mul_le_mul_right (hgn.trans (mul_le_mul_right hfn _)) _)) _
      _ = ENNReal.ofReal (2 * (2 * (K ^ 2)⁻¹) * (C₂ * (C₁ * 32))) * eLpNorm u 2 volume := by
          rw [ENNReal.ofReal_mul (p := 2 * (2 * (K ^ 2)⁻¹)) (by positivity),
            ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul (p := C₁) (by linarith)]
          simp only [mul_assoc]
      _ = _ := by congr 2; ring

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
/-- `b.s7.torus`, §7.3. -/
theorem Flow.Torus.proof : Flow.Torus.Stmt := by
  obtain ⟨C, H⟩ := torus_measurable
  refine ⟨C, fun σ K K' u hσ hK hKK _ h2 h0 P hP => ?_⟩
  -- a measurable function in the class of `u`
  set w : Plane → ℝ := (openSquare 0 3).indicator (h2.aestronglyMeasurable.mk u) with hw
  have hSm := (LocalSpace.isOpen_square (0 : Plane) 3).measurableSet
  have hwm : Measurable w :=
    h2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hSm
  have he : u =ᵐ[volume] w := by
    filter_upwards [h2.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hxS : x ∈ openSquare 0 3
    · rw [hw, indicator_of_mem hxS, hx]
    · rw [hw, indicator_of_notMem hxS, h0 x hxS]
  have e1 (F : Plane → ℝ) : ∫ y, F y * u y = ∫ y, F y * w y :=
    integral_congr_ae (he.mono fun y hy => by simp only [hy])
  have h := H σ K K' w hσ hK hKK hwm (h2.ae_eq he) (fun x hx => indicator_of_notMem hx _) P
    fun k x => by
      rw [hP, integral_congr_ae he]
      simp only [e1]
  simp only [← e1, ← eLpNorm_congr_ae he] at h
  exact h

end PlanarDrift
