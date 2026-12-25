module

public import PlanarDrift.Statements.Bg.Regularity
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Local

/-! Proof of `Bg.H1Lp.Stmt` (node `b.sobolev.w11`, §6.4, §10.1): `H¹` of a square is
contained in `L^q`. For a point `x` of the square `Q` and `0 < s ≤ 1` let `Q_s(x) = x + s (Q -
x)`, a square in `Q` which contains `x`. The averages of `u` over `Q_s(x)` and `Q_{s/2}(x)` differ
by at most `C (∫_{Q_s(x)} |∇u|²)^{1/2}`, by Poincaré's inequality. The norm in `L^q` of this
function of `x` is at most `C (s l)^{2/q} ‖∇u‖₂`, and the sum over `s = 2^{-j}` converges. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace Hoelder

/-- The centre of the square `x + s (Q - x)`. -/
private noncomputable def shrinkCentre (z x : Plane) (s : ℝ) : Plane := z + (1 - s) • (x - z)

private theorem shrinkCentre_sub (z x : Plane) (s : ℝ) (i : Fin 2) :
    shrinkCentre z x s i - z i = (1 - s) * (x i - z i) := by simp [shrinkCentre]

private theorem sub_subset {z x : Plane} {l s t : ℝ} (hx : x ∈ openSquare z l) (hst : s ≤ t) :
    openSquare (shrinkCentre z x s) (s * l) ⊆ openSquare (shrinkCentre z x t) (t * l) := by
  refine openSquare_subset fun i => ?_
  have e : shrinkCentre z x s i - shrinkCentre z x t i = (t - s) * (x i - z i) := by
    have := shrinkCentre_sub z x s i
    have := shrinkCentre_sub z x t i
    linarith
  rw [e, abs_mul, abs_of_nonneg (by linarith)]
  have := mul_le_mul_of_nonneg_left (hx i).le (sub_nonneg.2 hst)
  linarith

private theorem shrinkCentre_one (z x : Plane) : shrinkCentre z x 1 = z := by simp [shrinkCentre]

private theorem mem_sub {z x : Plane} {l s : ℝ} (hs : 0 < s) (hx : x ∈ openSquare z l) :
    x ∈ openSquare (shrinkCentre z x s) (s * l) := fun i => by
  have e : x i - shrinkCentre z x s i = s * (x i - z i) := by
    have := shrinkCentre_sub z x s i
    linarith
  rw [e, abs_mul, abs_of_pos hs]
  have := mul_lt_mul_of_pos_left (hx i) hs
  linarith

private theorem measurableSet_graph (z : Plane) (s r : ℝ) :
    MeasurableSet {a : Plane × Plane | a.2 ∈ openSquare (shrinkCentre z a.1 s) r} := by
  have : {a : Plane × Plane | a.2 ∈ openSquare (shrinkCentre z a.1 s) r} =
      ⋂ i, {a : Plane × Plane | |a.2 i - (z + (1 - s) • (a.1 - z)) i| < r / 2} := by
    ext a; simp [openSquare, shrinkCentre]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)

/-- Interpolation between the bounds in `L^∞` and `L¹` of the square of a function. -/
private theorem eLpNorm_le_of_sq {μ : Measure Plane} {f : Plane → ℝ} {E : Plane → ℝ≥0∞}
    {B V P : ℝ≥0∞} {q : ℝ} (hq : 2 ≤ q) (hf : AEStronglyMeasurable f μ) (hP : P ≠ ⊤) (hB : B ≠ ⊤)
    (hE : ∀ x, E x ≤ P) (hEV : ∫⁻ x, E x ∂μ ≤ V * P)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B * E x ^ (1 / 2 : ℝ)) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ B * V ^ (1 / q) * P ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) (by simp) hf,
    ENNReal.toReal_ofReal hq0.le]
  have h1 : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤ (B * V ^ (1 / q) * P ^ (1 / 2 : ℝ)) ^ q := by
    calc ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤ ∫⁻ x, B ^ q * P ^ (q / 2 - 1) * E x ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with x hx
          refine (ENNReal.rpow_le_rpow hx hq0.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, mul_assoc, ← ENNReal.rpow_mul]
          gcongr
          have e : 1 / 2 * q = (q / 2 - 1) + 1 := by ring
          rw [e, ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
          gcongr
          exacts [by linarith, hE x]
      _ ≤ B ^ q * P ^ (q / 2 - 1) * (V * P) := by
          rw [lintegral_const_mul']
          · gcongr
          · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le hB)
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) hP)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          have e : 1 / 2 * q = (q / 2 - 1) + 1 := by ring
          rw [e, ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
          ring
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- The energy in the square `x + s (Q - x)`, integrated over `x ∈ Q`. -/
private theorem lintegral_energy_le (z : Plane) {l s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in openSquare z l, ∫⁻ y in openSquare (shrinkCentre z x s) (s * l), g y ≤
      ENNReal.ofReal (2 * (s * l)) ^ 2 * ∫⁻ y in openSquare z l, g y := by
  have hQ := (Spaces.isOpen_openSquare z l).measurableSet
  have hm := measurableSet_graph z s (s * l)
  let k : Plane → Plane → ℝ≥0∞ := fun x y =>
    {a : Plane × Plane | a.2 ∈ openSquare (shrinkCentre z a.1 s) (s * l)}.indicator
      (fun a => g a.2) (x, y)
  have hk : Measurable (Function.uncurry k) := (hg.comp measurable_snd).indicator hm
  calc _ = ∫⁻ x in openSquare z l, ∫⁻ y, k x y := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_indicator (Spaces.isOpen_openSquare _ _).measurableSet]
        rfl
    _ = ∫⁻ y, ∫⁻ x in openSquare z l, k x y := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ ∫⁻ y, (openSquare z l).indicator (fun y => ENNReal.ofReal (2 * (s * l)) ^ 2 * g y) y := by
        refine lintegral_mono fun y => ?_
        rw [← lintegral_indicator hQ]
        have key (x : Plane) : (openSquare z l).indicator (fun x => k x y) x ≤
            (openSquare y (2 * (s * l))).indicator
              (fun _ => (openSquare z l).indicator g y) x := by
          by_cases hx : x ∈ openSquare z l
          · rw [indicator_of_mem hx]
            by_cases hy : y ∈ openSquare (shrinkCentre z x s) (s * l)
            · have h1 := sub_subset hx hs1 hy
              rw [shrinkCentre_one, one_mul] at h1
              have h2 : x ∈ openSquare y (2 * (s * l)) := fun i => by
                have a := mem_sub hs hx i
                have b := hy i
                rw [abs_sub_comm] at b
                have := abs_sub_le (x i) (shrinkCentre z x s i) (y i)
                linarith
              rw [indicator_of_mem h2, indicator_of_mem h1]
              exact indicator_le_self _ _ _
            · have : k x y = 0 := indicator_of_notMem (by simpa using hy) _
              rw [this]; exact zero_le
          · rw [indicator_of_notMem hx]; exact zero_le
        refine (lintegral_mono key).trans ?_
        rw [lintegral_indicator_const (Spaces.isOpen_openSquare _ _).measurableSet,
          volume_openSquare]
        by_cases hy : y ∈ openSquare z l
        · simp [indicator_of_mem hy, mul_comm]
        · simp [indicator_of_notMem hy]
    _ = _ := by
        rw [lintegral_indicator hQ, lintegral_const_mul _ hg]

end Hoelder

open Hoelder

theorem Bg.H1Lp.proof : Bg.H1Lp.Stmt := by
  obtain ⟨C, hC, hmean⟩ := exists_mean_bound
  intro q hq
  have hq0 : 0 < q := by linarith
  set r : ℝ := (1 / 2 : ℝ) ^ (2 / q) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨2 * C * 2 ^ (2 / q) * (1 - r)⁻¹, fun z l u₀ p₀ hl h₀ => ?_⟩
  set Q := openSquare z l with hQdef
  have hQ : MeasurableSet Q := (Spaces.isOpen_openSquare z l).measurableSet
  have : IsFiniteMeasure (volume.restrict Q) := Spaces.isFiniteMeasure_openSquare z l
  -- measurable representatives
  obtain ⟨u, hum, hu⟩ := h₀.memLp.aestronglyMeasurable
  obtain ⟨p, hpm, hp⟩ := h₀.gradMemLp.aestronglyMeasurable
  have h : IsH1 Q u p := h₀.congr_ae hu hp
  have ea : ⨍ y in Q, u₀ y = ⨍ y in Q, u y := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hu]
  have e1 : (fun x => u₀ x - ⨍ y in Q, u₀ y) =ᵐ[volume.restrict Q]
      fun x => u x - ⨍ y in Q, u y := by
    filter_upwards [hu] with x hx
    rw [hx, ea]
  rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae hp]
  set P : ℝ≥0∞ := ∫⁻ y in Q, ‖p y‖ₑ ^ 2 with hPdef
  have hgm : Measurable fun y => ‖p y‖ₑ ^ 2 := hpm.enorm.pow_const 2
  have normP {S : Set Plane} (hS : S ⊆ Q) :
      ENNReal.ofReal √(∫ x in S, ‖p x‖ ^ 2) = (∫⁻ y in S, ‖p y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    have m := h.gradMemLp.mono_measure (Measure.restrict_mono hS le_rfl)
    rw [← eLpNorm_two_eq_ofReal_sqrt m, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      m.aestronglyMeasurable]
    simp
  have hP2 : eLpNorm p 2 (volume.restrict Q) = P ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq_ofReal_sqrt h.gradMemLp, normP subset_rfl]
  have hP : P ≠ ⊤ := fun hc => by
    have := h.gradMemLp.eLpNorm_ne_top
    rw [hP2, hc] at this
    simp at this
  rw [hP2]
  -- the averages over the squares `x + 2^{-j} (Q - x)`
  let s (j : ℕ) : ℝ := (1 / 2) ^ j
  have hs0 j : 0 < s j := by positivity
  have hs1 j : s j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hss j : s (j + 1) = s j / 2 := by simp only [s, pow_succ]; ring
  let T (j : ℕ) (x : Plane) : ℝ := ⨍ y in openSquare (shrinkCentre z x (s j)) (s j * l), u y
  let E (j : ℕ) (x : Plane) : ℝ≥0∞ :=
    ∫⁻ y in openSquare (shrinkCentre z x (s j)) (s j * l) ∩ Q, ‖p y‖ₑ ^ 2
  have sub1 {x : Plane} (hx : x ∈ Q) (j : ℕ) :
      openSquare (shrinkCentre z x (s j)) (s j * l) ⊆ Q := by
    have := sub_subset hx (hs1 j)
    rwa [shrinkCentre_one, one_mul] at this
  have hTm j : AEStronglyMeasurable (T j) (volume.restrict Q) := by
    have hm := measurableSet_graph z (s j) (s j * l)
    have h1 : StronglyMeasurable (Function.uncurry fun x y : Plane =>
        {a : Plane × Plane | a.2 ∈ openSquare (shrinkCentre z a.1 (s j)) (s j * l)}.indicator
          (fun a => u a.2) (x, y)) := (hum.comp_measurable measurable_snd).indicator hm
    have h2 := (h1.integral_prod_right (ν := volume)).const_mul (((s j * l) ^ 2)⁻¹)
    refine h2.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
    have := hs0 j
    simp only [T]
    rw [setAverage_eq, volume_real_openSquare _ (by positivity), smul_eq_mul,
      ← integral_indicator (Spaces.isOpen_openSquare _ _).measurableSet]
    rfl
  -- one step
  have step (j : ℕ) : eLpNorm (T (j + 1) - T j) (ENNReal.ofReal q) (volume.restrict Q) ≤
      ENNReal.ofReal (2 * C * 2 ^ (2 / q) * l ^ (2 / q) * r ^ j) * P ^ (1 / 2 : ℝ) := by
    have hj := hs0 j
    refine (eLpNorm_le_of_sq (E := E j) (B := ENNReal.ofReal (2 * C))
      (V := ENNReal.ofReal (2 * (s j * l)) ^ 2) hq ((hTm _).sub (hTm _)) hP ENNReal.ofReal_ne_top
      (fun x => lintegral_mono_set inter_subset_right) ?_ ?_).trans (le_of_eq ?_)
    · refine (lintegral_mono fun x => lintegral_mono_set inter_subset_left).trans
        (lintegral_energy_le z (hs0 j) (hs1 j) hgm)
    · filter_upwards [ae_restrict_mem hQ] with x hx
      have b := hmean (shrinkCentre z x (s j)) (shrinkCentre z x (s (j + 1))) (s j * l)
        (s (j + 1) * l) u p (by have := hs0 (j + 1); positivity) (by positivity)
        (sub_subset hx (by rw [hss]; linarith)) (h.mono (Spaces.isOpen_openSquare _ _) (sub1 hx j))
      have e2 : C * (s j * l / (s (j + 1) * l)) = 2 * C := by rw [hss]; field_simp
      rw [e2] at b
      simp only [E, inter_eq_left.2 (sub1 hx j)]
      rw [← normP (sub1 hx j), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal b
    · congr 1
      rw [← ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e3 : ((2 * (s j * l)) ^ 2) ^ (1 / q) = 2 ^ (2 / q) * (r ^ j * l ^ (2 / q)) := by
        have e4 : ((2 : ℕ) : ℝ) * (1 / q) = 2 / q := by push_cast; ring
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), e4, Real.mul_rpow (by norm_num)
          (by positivity), Real.mul_rpow hj.le hl.le, hr, ← Real.rpow_natCast _ j,
          ← Real.rpow_mul (by norm_num), mul_comm (2 / q) (j : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      rw [e3]; ring
  -- the sum
  have total (n : ℕ) : eLpNorm (T n - T 0) (ENNReal.ofReal q) (volume.restrict Q) ≤
      ENNReal.ofReal (2 * C * 2 ^ (2 / q) * (1 - r)⁻¹ * l ^ (2 / q)) * P ^ (1 / 2 : ℝ) := by
    rw [← Finset.sum_range_sub]
    refine (eLpNorm_sum_le (by simp; linarith)).trans ?_
    refine (Finset.sum_le_sum fun j _ => step j).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
      ← Finset.mul_sum]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0.le hr1]
      exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0.le i
    calc _ ≤ 2 * C * 2 ^ (2 / q) * l ^ (2 / q) * (1 - r)⁻¹ := by gcongr
      _ = _ := by ring
  -- the limit
  have hint : Integrable (Q.indicator u) volume :=
    (integrable_indicator_iff hQ).2 (h.memLp.integrable (by simp))
  have lim : ∀ᵐ x ∂volume.restrict Q, Tendsto (fun n => (T n - T 0) x) atTop
      (𝓝 (u x - ⨍ y in Q, u y)) := by
    filter_upwards [ae_restrict_mem hQ, ae_restrict_of_ae (ae_tendsto_average_openSquare hint)]
      with x hx hx2
    have t := hx2 (fun σ => shrinkCentre z x (σ / l)) l hl fun σ h1 h2 => by
      have := mem_sub (s := σ / l) (by positivity) hx
      rwa [div_mul_cancel₀ _ hl.ne'] at this
    have ts : Tendsto (fun n => s n * l) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => mul_pos (hs0 n) hl⟩
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const l
      rwa [zero_mul] at this
    have t2 := t.comp ts
    rw [indicator_of_mem hx] at t2
    have e0 : T 0 x = ⨍ y in Q, u y := by simp [T, s, shrinkCentre_one, hQdef]
    simp only [Pi.sub_apply, e0]
    refine (t2.congr fun n => ?_).sub_const _
    simp only [Function.comp_apply, mul_div_cancel_right₀ _ hl.ne', T]
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun (Spaces.isOpen_openSquare _ _).measurableSet fun y hy => ?_
    exact indicator_of_mem (sub1 hx n hy) _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hTm n).sub (hTm 0)) _
    (h.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const) lim).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (total n)

/-- A function in `H¹` of a square is in `L⁴` of the square. -/
theorem IsH1.memLp_four {z : Plane} {l : ℝ} (hl : 0 < l) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) u p) : MemLp u 4 (volume.restrict (openSquare z l)) := by
  have := LocalSpace.isFiniteMeasure_restrict z l
  obtain ⟨C, hC⟩ := Bg.H1Lp.proof 4 (by norm_num)
  have h1 := hC z l u p hl h
  rw [show ENNReal.ofReal 4 = 4 by norm_num] at h1
  have h2 : MemLp (fun x => u x - ⨍ y in openSquare z l, u y) 4
      (volume.restrict (openSquare z l)) :=
    lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.gradMemLp)
  refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).1
    (h2.add (memLp_const (⨍ y in openSquare z l, u y)))
  exact sub_add_cancel _ _

end PlanarDrift
