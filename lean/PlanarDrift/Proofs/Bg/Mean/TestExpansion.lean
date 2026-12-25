module

public import PlanarDrift.Statements.Bg.ProbTests
public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Bg.Mean.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.PSeries
import PlanarDrift.Proofs.Flow.Bonds.Weights
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Bg.TestExpansion.Stmt` of node `b.testexpansion`, §11.4: a test function supported in a
ball of radius `t`, with ten derivatives of size `t⁻ʲ`, is a series in the translates and dilates
of countably many fixed functions, with coefficients of size `(1 + |m|)⁻¹⁰`. The functions are a
cutoff times the cosines and sines of period four. -/

public section

open MeasureTheory Set
open scoped Real RealInnerProductSpace

namespace PlanarDrift

/-- A plane wave has `k`-th derivative at most `‖w‖ ^ k`. -/
private theorem norm_iteratedFDeriv_wave {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf1 : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ 1) (w : Plane) (k : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ k (fun y => f ⟪w, y⟫) z‖ ≤ ‖w‖ ^ k := by
  have h : (fun y => f ⟪w, y⟫) = f ∘ (innerSL ℝ w) := rfl
  rw [h, (innerSL ℝ w).iteratedFDeriv_comp_right hf z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, innerSL_apply_norm, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hf1 _ _)

/-- A function times a plane wave, up to the fourth derivative. -/
private theorem norm_iteratedFDeriv_mul_wave {χ : Plane → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {K : ℝ} (hK : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j χ y‖ ≤ K) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf1 : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ 1)
    (w : Plane) {B : ℝ} (hB : 1 ≤ B) (hw : ‖w‖ ≤ B) {j : ℕ} (hj : j ≤ 4) (y : Plane) :
    ‖iteratedFDeriv ℝ j (fun z => χ z * f ⟪w, z⟫) y‖ ≤ 16 * K * B ^ 4 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) y)
  have hwave : ContDiff ℝ (⊤ : ℕ∞) fun z : Plane => f ⟪w, z⟫ :=
    hf.comp (innerSL ℝ w).contDiff
  refine (norm_iteratedFDeriv_mul_le hχ hwave y (n := j) (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ y‖
          * ‖iteratedFDeriv ℝ (j - i) (fun z => f ⟪w, z⟫) y‖
        ≤ (j.choose i : ℝ) * (K * B ^ 4) := by
    intro i hi
    have hij : i ≤ 4 := (Finset.mem_range_succ_iff.1 hi).trans hj
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hK i hij y) ?_ (norm_nonneg _) hK0)
      (Nat.cast_nonneg _)
    refine (norm_iteratedFDeriv_wave hf hf1 w _ y).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) hw _).trans (pow_le_pow_right₀ hB (by omega))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hj
  exact_mod_cast this

private theorem summable_sq_int : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have h1 : Summable fun k : ℤ => 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h1.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    rw [ite_eq_right hk, add_zero, one_div, ← sq_abs (k : ℝ)]
    have : 0 < |(k : ℝ)| := abs_pos.2 hk'
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ this.le (by linarith) 2)

private theorem summable_decay : Summable fun n : Fin 2 → ℤ =>
    ((1 + ‖latticePoint n‖) ^ 10)⁻¹ := by
  have h := summable_sq_int.mul_of_nonneg summable_sq_int (fun _ => by positivity)
    fun _ => by positivity
  have h' := (finTwoArrowEquiv ℤ).summable_iff.2 h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h'
  simp only [Function.comp_apply, finTwoArrowEquiv_apply]
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 : ℝ) ≤ 1 + ‖latticePoint n‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ∀ i, (1 + |(n i : ℝ)|) ^ 2 ≤ (1 + ‖latticePoint n‖) ^ 2 := fun i =>
    pow_le_pow_left₀ (by positivity) (by linarith [FlowBonds.abs_int_le n i]) 2
  calc (1 + |(n 0 : ℝ)|) ^ 2 * (1 + |(n 1 : ℝ)|) ^ 2
      ≤ (1 + ‖latticePoint n‖) ^ 2 * (1 + ‖latticePoint n‖) ^ 2 :=
        mul_le_mul (h2 0) (h2 1) (by positivity) (by positivity)
    _ = (1 + ‖latticePoint n‖) ^ 4 := by ring
    _ ≤ (1 + ‖latticePoint n‖) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)

/-- A bounded function supported in the disk of radius `5/4` has coefficients at most `16`. -/
private theorem norm_coeff_le {h : Plane → ℂ} (h1 : ∀ z, ‖h z‖ ≤ 1)
    (hs : tsupport h ⊆ Metric.closedBall 0 (5 / 4)) (w : Plane) : ‖BgMean.coeff h w‖ ≤ 16 := by
  set Q := openSquare (0 : Plane) 4 with hQ
  have h0 : ∀ z ∉ Q, h z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun hzs => hz fun i => ?_
    have h2 := (PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.1 (hs hzs))
    rw [Real.norm_eq_abs] at h2
    rw [PiLp.zero_apply, sub_zero]
    linarith
  have hfin : volume Q < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have := Hoelder.volume_real_openSquare (0 : Plane) (l := 4) (by norm_num)
    rw [← hQ, measureReal_def, htop] at this
    norm_num at this
  have heq : ∫ z in Q, Complex.exp (-((⟪w, z⟫ : ℝ) * Complex.I)) * h z
      = ∫ z, Complex.exp (-((⟪w, z⟫ : ℝ) * Complex.I)) * h z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [h0 z hz, mul_zero]
  rw [BgMean.coeff_eq, ← heq]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) hfin fun z _ => ?_).trans_eq ?_
  · rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h1 z
  · rw [Hoelder.volume_real_openSquare (0 : Plane) (by norm_num)]
    norm_num

/-- A sum over pairs with a bit, from the sums for the two values. -/
private theorem hasSum_prod_bool {α : Type*} {f : α × Bool → ℝ} {s : ℝ}
    (h0 : Summable fun a => f (a, false)) (h1 : Summable fun a => f (a, true))
    (h : HasSum (fun a => f (a, false) + f (a, true)) s) : HasSum f s := by
  have key : ∀ b : Bool, (Summable fun a => f (a, b)) →
      HasSum (fun p : α × Bool => if p.2 = b then f p else 0) (∑' a, f (a, b)) := by
    intro b hb
    refine (Function.Injective.hasSum_iff (g := fun a : α => (a, b))
      (fun a a' haa => (Prod.mk.inj haa).1) fun p hp => ?_).1 ?_
    · exact ite_eq_right fun hpb => hp ⟨p.1, Prod.ext rfl hpb.symm⟩
    · simpa [Function.comp_def] using hb.hasSum
  have hs : s = (∑' a, f (a, false)) + ∑' a, f (a, true) :=
    h.unique (h0.hasSum.add h1.hasSum)
  rw [hs]
  have := (key false h0).add (key true h1)
  refine this.congr_fun fun p => ?_
  obtain ⟨a, b⟩ := p
  cases b <;> simp

theorem Bg.TestExpansion.proof : Bg.TestExpansion.Stmt := by
  let χ : ContDiffBump (0 : Plane) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩
  have hχsm : ContDiff ℝ (⊤ : ℕ∞) (χ : Plane → ℝ) := χ.contDiff
  have hK : ∀ j : ℕ, ∃ K : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (χ : Plane → ℝ) y‖ ≤ K := fun j =>
    (hχsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv j)
  choose Kf hKf using hK
  set K := ∑ j ∈ Finset.range 5, |Kf j| with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKb : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j (χ : Plane → ℝ) y‖ ≤ K := fun j hj y =>
    (hKf j y).trans <| (le_abs_self _).trans <|
      Finset.single_le_sum (f := fun j => |Kf j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
  set C := 256 * K + 3 ^ 10 with hC
  set trig : Bool → ℝ → ℝ := fun b => if b then Real.sin else Real.cos with htrig
  have htsm : ∀ b, ContDiff ℝ (⊤ : ℕ∞) (trig b) := by
    intro b
    cases b
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have ht1 : ∀ b (k : ℕ) (x : ℝ), |iteratedDeriv k (trig b) x| ≤ 1 := by
    intro b
    cases b
    · exact Real.abs_iteratedDeriv_cos_le_one
    · exact Real.abs_iteratedDeriv_sin_le_one
  set e : (Fin 2 → ℤ) × Bool → Plane → ℝ :=
    fun m z => χ z * trig m.2 ⟪BgMean.freq m.1, z⟫ with he
  refine ⟨C, e, fun m => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hχsm.mul ((htsm _).comp (innerSL ℝ (BgMean.freq m.1)).contDiff)
  · refine (tsupport_mul_subset_left (f := (χ : Plane → ℝ))
      (g := fun z => trig m.2 ⟪BgMean.freq m.1, z⟫)).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change (7 / 4 : ℝ) < 2; norm_num)
  · intro j hj y
    have h1 : (1 : ℝ) ≤ 1 + ‖latticePoint m.1‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hfreq : ‖BgMean.freq m.1‖ ≤ 2 * (1 + ‖latticePoint m.1‖) := by
      rw [BgMean.freq_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul (by linarith [Real.pi_le_four]) (by linarith) (norm_nonneg _) (by norm_num)
    refine (norm_iteratedFDeriv_mul_wave hχsm hKb (htsm m.2) (ht1 m.2) _ (by linarith)
      hfreq hj y).trans ?_
    have h4 : (0 : ℝ) ≤ (1 + ‖latticePoint m.1‖) ^ 4 := by positivity
    calc 16 * K * (2 * (1 + ‖latticePoint m.1‖)) ^ 4
        = 256 * K * (1 + ‖latticePoint m.1‖) ^ 4 := by ring
      _ ≤ C * (1 + ‖latticePoint m.1‖) ^ 4 :=
          mul_le_mul_of_nonneg_right (by rw [hC]; linarith [pow_pos (three_pos (α := ℝ)) 10]) h4
  intro t x x' φ ht hxx' hφ hsupp hder
  -- the rescaled function
  set g : Plane → ℂ := fun z => (φ (x' + t • z) : ℂ) with hg
  have haff : ContDiff ℝ (⊤ : ℕ∞) fun z : Plane => x' + t • z :=
    contDiff_const.add (contDiff_const_smul t)
  have hgsm : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp (hφ.comp haff)
  have hg0 : ∀ z, g z ≠ 0 → ‖z‖ < 5 / 4 := by
    intro z hz
    have hz' : φ (x' + t • z) ≠ 0 := fun h => hz (by simp [hg, h])
    have h1 := mem_ball_iff_norm.1 (hsupp (subset_tsupport φ hz'))
    have h2 : ‖t • z‖ ≤ ‖x' + t • z - x‖ + ‖x - x'‖ := by
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
      abel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h2
    have h3 : t * ‖z‖ < t * (5 / 4) := by linarith
    exact lt_of_mul_lt_mul_left h3 ht.le
  have hgs : tsupport g ⊆ Metric.closedBall 0 (5 / 4) :=
    closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hg0 z hz).le) Metric.isClosed_closedBall
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall (0 : Plane) (5 / 4)).of_isClosed_subset (isClosed_tsupport _) hgs
  have hgd : ∀ j ≤ 10, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ 1 := by
    intro j hj z
    have hshift : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => φ (x' + y) :=
      hφ.comp (contDiff_const.add contDiff_id)
    have h1 : g = Complex.ofRealLI ∘
        ((fun y => φ (x' + y)) ∘ (t • ContinuousLinearMap.id ℝ Plane)) := rfl
    have h2 : ContDiff ℝ (⊤ : ℕ∞)
        ((fun y => φ (x' + y)) ∘ (t • ContinuousLinearMap.id ℝ Plane)) :=
      hshift.comp (t • ContinuousLinearMap.id ℝ Plane).contDiff
    rw [h1, Complex.ofRealLI.norm_iteratedFDeriv_comp_left h2.contDiffAt
        (by exact_mod_cast le_top),
      (t • ContinuousLinearMap.id ℝ Plane).iteratedFDeriv_comp_right hshift z
        (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : ‖t • ContinuousLinearMap.id ℝ Plane‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le ContinuousLinearMap.norm_id_le
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j)
      (norm_nonneg _)) ?_
    rw [mul_comm]
    exact hder j hj _
  -- the coefficients
  set c' : (Fin 2 → ℤ) → ℂ := fun n => (16 : ℂ)⁻¹ * BgMean.coeff g (BgMean.freq n) with hc'
  have hdecay : ∀ n, ‖c' n‖ ≤ 3 ^ 10 / (1 + ‖latticePoint n‖) ^ 10 := by
    intro n
    have hn0 : ‖c' n‖ = ‖BgMean.coeff g (BgMean.freq n)‖ / 16 := by
      rw [hc', norm_mul, norm_inv]
      norm_num
      ring
    rw [hn0, div_le_div_iff₀ (by norm_num) (by positivity)]
    by_cases hn : n = 0
    · have h0 : latticePoint n = 0 := by
        ext i
        simp [latticePoint, hn]
      have h16 := norm_coeff_le (fun z => by
        simpa using hgd 0 (by norm_num) z) hgs (BgMean.freq n)
      rw [h0, norm_zero, add_zero, one_pow, mul_one]
      exact h16.trans (by norm_num)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |n i|) Finset.univ_nonempty
    have hi1 : (1 : ℝ) ≤ |(n i : ℝ)| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
      have h1 : 1 ≤ |n j| := Int.one_le_abs hj
      exact_mod_cast h1.trans (hi j (Finset.mem_univ _))
    have hmax : ∀ j, |(n j : ℝ)| ≤ |(n i : ℝ)| := fun j => by
      exact_mod_cast hi j (Finset.mem_univ _)
    have hnorm : 1 + ‖latticePoint n‖ ≤ 3 * |(n i : ℝ)| := by
      have h1 : ‖latticePoint n‖ ≤ 2 * |(n i : ℝ)| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
        have h2 : ∀ j, ‖latticePoint n j‖ ^ 2 ≤ |(n i : ℝ)| ^ 2 := fun j =>
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [latticePoint] using hmax j) 2
        nlinarith [h2 0, h2 1]
      linarith
    set v : Plane := EuclideanSpace.single i 1 with hv
    have hv1 : ‖v‖ = 1 := by simp [hv]
    have hwv : ⟪BgMean.freq n, v⟫ = π / 2 * n i := by
      rw [hv, EuclideanSpace.inner_single_right, BgMean.freq_apply]
      simp
    obtain ⟨h, h1, h2, h3⟩ :=
      BgMean.exists_coeff_derivative hgsm hgc (BgMean.freq n) v 10
    have h16 : ‖BgMean.coeff h (BgMean.freq n)‖ ≤ 16 := by
      refine norm_coeff_le (fun z => ?_) (h3.trans hgs) _
      refine (h2 z).trans ?_
      rw [hv1, one_pow, mul_one]
      exact hgd 10 le_rfl z
    rw [h1, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, hwv] at h16
    have ha : |(n i : ℝ)| ≤ |π / 2 * n i| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])
    calc ‖BgMean.coeff g (BgMean.freq n)‖ * (1 + ‖latticePoint n‖) ^ 10
        ≤ ‖BgMean.coeff g (BgMean.freq n)‖ * (3 * |π / 2 * n i|) ^ 10 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (hnorm.trans (by linarith)) 10
      _ = 3 ^ 10 * (|π / 2 * n i| ^ 10 * ‖BgMean.coeff g (BgMean.freq n)‖) := by
          rw [mul_pow]
          ring
      _ ≤ 3 ^ 10 * 16 := mul_le_mul_of_nonneg_left h16 (by positivity)
  have hsumd : Summable fun n : Fin 2 → ℤ => 3 ^ 10 / (1 + ‖latticePoint n‖) ^ 10 := by
    simpa only [div_eq_mul_inv] using summable_decay.mul_left (3 ^ 10 : ℝ)
  have hsumc : Summable fun n => BgMean.coeff g (BgMean.freq n) := by
    refine ((Summable.of_norm_bounded hsumd hdecay).mul_left (16 : ℂ)).congr fun n => ?_
    rw [hc']
    exact mul_inv_cancel_left₀ (by norm_num) _
  set c : (Fin 2 → ℤ) × Bool → ℝ := fun m => if m.2 then -(c' m.1).im else (c' m.1).re with hc
  have hcle : ∀ m, |c m| ≤ ‖c' m.1‖ := by
    rintro ⟨n, b⟩
    cases b
    · exact Complex.abs_re_le_norm _
    · change |-(c' n).im| ≤ _
      rw [abs_neg]
      exact Complex.abs_im_le_norm _
  refine ⟨c, fun m => ?_, fun y => ?_⟩
  · refine (hcle m).trans <| (hdecay m.1).trans ?_
    exact div_le_div_of_nonneg_right (by rw [hC]; linarith) (by positivity)
  set z : Plane := t⁻¹ • (y - x') with hz
  have hgz : g z = (φ y : ℂ) := by
    have : x' + t • z = y := by
      rw [hz, smul_inv_smul₀ ht.ne']
      abel
    simp only [hg, this]
  by_cases hχz : (χ : Plane → ℝ) z = 0
  · have hφy : φ y = 0 := by
      by_contra h
      have h1 : g z ≠ 0 := by
        rw [hgz]
        exact_mod_cast h
      have h2 : (χ : Plane → ℝ) z = 1 := by
        refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
        exact (hg0 z h1).le.trans (by change (5 / 4 : ℝ) ≤ 3 / 2; norm_num)
      rw [h2] at hχz
      exact one_ne_zero hχz
    have h0 : (fun m => c m * e m z) = fun _ => 0 := by
      funext m
      simp only [he, hχz, zero_mul, mul_zero]
    rw [h0, hφy]
    exact hasSum_zero
  have hz2 : ∀ i, |z i| < 2 := by
    intro i
    have h1 : ‖z‖ < 7 / 4 := by
      by_contra h
      refine hχz (χ.zero_of_le_dist ?_)
      rw [dist_zero_right]
      exact not_lt.1 h
    have h2 := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    linarith
  have hF := BgMean.hasSum_fourier_square hgsm.continuous (fun w hw i => by
    have h1 := PiLp.norm_apply_le w i
    rw [Real.norm_eq_abs] at h1
    linarith [hg0 w hw]) hsumc hz2
  have hre := (Complex.hasSum_re hF).mul_left ((χ : Plane → ℝ) z)
  have hval : (χ : Plane → ℝ) z * (g z).re = φ y := by
    rw [hgz, Complex.ofReal_re]
    by_cases h : φ y = 0
    · rw [h, mul_zero]
    have h1 : g z ≠ 0 := by
      rw [hgz]
      exact_mod_cast h
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((hg0 z h1).le.trans (by change (5 / 4 : ℝ) ≤ 3 / 2; norm_num))), one_mul]
  rw [hval] at hre
  have hsummable : ∀ b : Bool, Summable fun n => c (n, b) * e (n, b) z := by
    intro b
    refine Summable.of_norm_bounded (hsumd.mul_right |(χ : Plane → ℝ) z|) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((hcle (n, b)).trans (hdecay n)) ?_ (abs_nonneg _) (by positivity)
    simp only [he, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    cases b
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  refine hasSum_prod_bool (hsummable false) (hsummable true) (hre.congr_fun fun n => ?_)
  have h1 : c (n, false) = (c' n).re := rfl
  have h2 : c (n, true) = -(c' n).im := rfl
  have h3 : e (n, false) z = χ z * Real.cos ⟪BgMean.freq n, z⟫ := rfl
  have h4 : e (n, true) z = χ z * Real.sin ⟪BgMean.freq n, z⟫ := rfl
  have h5 : (16 : ℂ)⁻¹ * BgMean.coeff g (BgMean.freq n) = c' n := rfl
  rw [h1, h2, h3, h4, h5]
  generalize c' n = a
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

end PlanarDrift
