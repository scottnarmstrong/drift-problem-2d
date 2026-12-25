module

public import PlanarDrift.Proofs.Model.KilledA.Plane

/-! The first series of the resolvent at large masses satisfies `IsBorn` (§5.1). For the
kernel integrated over its first variable, the integrals of the terms are continuous, and their sum
converges uniformly. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open Res

variable {η Λ H : ℝ} {b : Plane → Plane} {h : Plane → ℝ}

theorem toReal_bornDensity (x y : Plane) :
    (bornDensity η b Λ x y).toReal = max (bornKer η b Λ x y) 0 := ENNReal.toReal_ofReal' ..

/-- The integral of a term over its first variable. -/
private theorem term_facts (hB : IsBase η Λ b) (hh : IsBdd H h) (n : ℕ) :
    Continuous (fun y => ∫ x, bornTerm η b Λ n x y * h x) ∧
      ∀ y, Integrable (fun x => bornTerm η b Λ n x y * h x) ∧
        |∫ x, bornTerm η b Λ n x y * h x| ≤ H * (Λ⁻¹ * (Real.pi / 8) ^ n) := by
  have hi : ∀ n y, Integrable (fun x => bornTerm η b Λ n x y * h x) ∧
      |∫ x, bornTerm η b Λ n x y * h x| ≤ H * (Λ⁻¹ * (Real.pi / 8) ^ n) := fun n y => by
    obtain ⟨i1, i2⟩ := integrable_bornTerm_left hB n y
    refine ⟨i1.mul_bdd (c := H) hh.meas.aestronglyMeasurable (.of_forall hh.le), ?_⟩
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (i1.abs.const_mul H)
      (.of_forall fun x => ?_)).trans ?_
    · simp only [abs_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hh.le x) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left i2 hh.nonneg
  refine ⟨?_, hi n⟩
  cases n with
  | zero =>
    refine (contDiff_conv hB.pos hh).continuous.congr fun y => ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [bornTerm]
    rw [← Kernels.yukawa_neg, neg_sub]
  | succ n =>
    set F : Plane → ℝ := fun z => ∫ x, bornTerm η b Λ n x z * h x with hF
    have hbm := measurable_bornTerm (η := η) (Λ := Λ) hB.meas n
    have hFm : Measurable F := by
      have h1 : Measurable fun q : Plane × Plane => bornTerm η b Λ n q.2 q.1 * h q.2 :=
        (measurable_uncurry_comp hbm measurable_snd measurable_fst).mul
          (hh.meas.comp measurable_snd)
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    refine (continuous_integral_stepKer hB hFm fun z => (hi n z).2).neg.congr fun y => ?_
    have hs : Measurable fun z => stepKer η b Λ z y := measurable_stepKer_left hB y
    have hint : Integrable (fun q : Plane × Plane =>
        bornTerm η b Λ n q.1 q.2 * h q.1 * stepKer η b Λ q.2 y) (volume.prod volume) := by
      have hm : Measurable fun q : Plane × Plane =>
          bornTerm η b Λ n q.1 q.2 * h q.1 * stepKer η b Λ q.2 y :=
        ((measurable_uncurry_comp hbm measurable_fst measurable_snd).mul
          (hh.meas.comp measurable_fst)).mul (hs.comp measurable_snd)
      have hm' : Measurable fun q : Plane × Plane =>
          ‖bornTerm η b Λ n q.1 q.2 * h q.1 * stepKer η b Λ q.2 y‖ₑ := hm.enorm
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hm'.aemeasurable]
      calc ∫⁻ z, ∫⁻ x, ‖bornTerm η b Λ n x z * h x * stepKer η b Λ z y‖ₑ
          ≤ ∫⁻ z, ENNReal.ofReal H * ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) *
              ‖stepKer η b Λ z y‖ₑ := by
            refine lintegral_mono fun z => ?_
            simp only [enorm_mul]
            rw [lintegral_mul_const' _ _ enorm_ne_top]
            gcongr
            calc ∫⁻ x, ‖bornTerm η b Λ n x z‖ₑ * ‖h x‖ₑ
                ≤ ∫⁻ x, ENNReal.ofReal H * ‖bornTerm η b Λ n x z‖ₑ := by
                  refine lintegral_mono fun x => ?_
                  rw [mul_comm]
                  gcongr
                  rw [Real.enorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hh.le x)
              _ ≤ _ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  gcongr
                  exact lintegral_bornTerm_left hB n z
        _ < ∞ := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top)]
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ENNReal.ofReal_lt_top) ((lintegral_stepKer_left hB y).trans_lt ENNReal.ofReal_lt_top)
    have e := integral_integral_swap
      (f := fun x z => bornTerm η b Λ n x z * h x * stepKer η b Λ z y) hint
    calc -∫ z, F z * stepKer η b Λ z y
        = -∫ z, ∫ x, bornTerm η b Λ n x z * h x * stepKer η b Λ z y := by
          simp only [hF, integral_mul_const]
      _ = -∫ x, ∫ z, bornTerm η b Λ n x z * h x * stepKer η b Λ z y := by rw [e]
      _ = ∫ x, bornTerm η b Λ (n + 1) x y * h x := by
          rw [← integral_neg]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [bornTerm_succ, neg_mul, ← integral_mul_const]
          congr 1
          refine integral_congr_ae (.of_forall fun z => ?_)
          ring

private theorem integrable_bornKer_left (h : IsBase η Λ b) (y : Plane) :
    Integrable (fun x => bornKer η b Λ x y) := by
  have hm : Measurable fun x => bornKer η b Λ x y :=
    measurable_uncurry_comp (measurable_bornKer h) measurable_id measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hp := h.pos
  calc ∫⁻ x, ‖bornKer η b Λ x y‖ₑ ≤ ∫⁻ x, ∑' n, ‖bornTerm η b Λ n x y‖ₑ :=
        lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ x, ‖bornTerm η b Λ n x y‖ₑ := lintegral_tsum fun n =>
        (measurable_uncurry_comp (measurable_bornTerm h.meas n) measurable_id
          measurable_const).enorm.aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Λ⁻¹ * (Real.pi / 8) ^ n) :=
        ENNReal.tsum_le_tsum fun n => lintegral_bornTerm_left h n y
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_pi_div_eight.mul_left _)]
        exact ENNReal.ofReal_lt_top

/-- The kernel integrated over its first variable. -/
private theorem flip_facts (hB : IsBase η Λ b) (hh : IsBdd H h) :
    ∃ w : Plane → ℝ, Continuous w ∧ (∃ M, ∀ y, |w y| ≤ M) ∧
      ∀ y, Integrable (fun x => bornKer η b Λ x y * h x) ∧ ∫ x, bornKer η b Λ x y * h x = w y := by
  set a : ℕ → ℝ := fun n => H * (Λ⁻¹ * (Real.pi / 8) ^ n) with ha
  have hs : Summable a := (summable_pi_div_eight.mul_left Λ⁻¹).mul_left H
  have ht := term_facts hB hh
  refine ⟨fun y => ∑' n, ∫ x, bornTerm η b Λ n x y * h x,
    continuous_tsum (fun n => (ht n).1) hs fun n y => ((ht n).2 y).2,
    ⟨∑' n, a n, fun y => (Real.norm_eq_abs _).symm.trans_le
      (tsum_of_norm_bounded hs.hasSum fun n => ((ht n).2 y).2)⟩, fun y => ?_⟩
  have hL : ∀ n, ∫ x, ‖bornTerm η b Λ n x y * h x‖ ≤ a n := fun n => by
    obtain ⟨i1, i2⟩ := integrable_bornTerm_left hB n y
    refine (integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _) (i1.abs.const_mul H)
      (.of_forall fun x => ?_)).trans ?_
    · simp only [norm_mul, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hh.le x) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left i2 hh.nonneg
  have hsum : Summable fun n => ∫ x, ‖bornTerm η b Λ n x y * h x‖ :=
    hs.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hL
  have e : (fun x => bornKer η b Λ x y * h x) = fun x => ∑' n, bornTerm η b Λ n x y * h x :=
    funext fun x => by rw [bornKer, tsum_mul_right]
  refine ⟨(integrable_bornKer_left hB y).mul_bdd (c := H) hh.meas.aestronglyMeasurable
    (.of_forall hh.le), ?_⟩
  rw [e]
  exact (integral_tsum_of_summable_integral_norm (fun n => ((ht n).2 y).1) hsum).symm

/-- `IsBorn` for every drift. -/
theorem isBorn (hη : 0 ≤ η) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) : IsBorn η b where
  eta_nonneg := hη
  drift_meas := hb
  drift_le := hb1
  meas := fun Λ hΛ hH => (measurable_bornKer ⟨hη, hΛ, hH, hb, hb1⟩).ennreal_ofReal
  sol := by
    intro Λ hΛ hH h C hhm hhC
    have hB : IsBase η Λ b := ⟨hη, hΛ, hH, hb, hb1⟩
    have hh : IsBdd C h := ⟨hhm, hhC⟩
    obtain ⟨h1, h2, -, h4⟩ := bornOp_facts hB hh
    refine ⟨bornOp η b Λ h, h1, ⟨_, h2⟩, h4, fun x => ?_⟩
    have e : (fun y => bornKer η b Λ x y * h y) =ᵐ[volume]
        fun y => (bornDensity η b Λ x y).toReal * h y := by
      filter_upwards [bornKer_nonneg_ae hB x] with y hy
      rw [toReal_bornDensity, max_eq_left hy]
    exact ⟨(integrable_bornKer_mul hB hh x).congr e, (integral_congr_ae e).symm⟩
  flip := by
    intro Λ hΛ hH h C hhm hhC
    have hB : IsBase η Λ b := ⟨hη, hΛ, hH, hb, hb1⟩
    obtain ⟨w, h1, h2, h3⟩ := flip_facts hB ⟨hhm, hhC⟩
    refine ⟨w, h1, h2, fun y => ?_⟩
    have e : (fun x => bornKer η b Λ x y * h x) =ᵐ[volume]
        fun x => (bornDensity η b Λ x y).toReal * h x := by
      filter_upwards [Measure.ae_ne volume y] with x hx
      rw [toReal_bornDensity, max_eq_left]
      exact ((Resolvent.Born.proof η Λ b hη hΛ hH hb hb1).2.2.2 x y).2 hx
    exact ⟨(h3 y).1.congr e, (integral_congr_ae e).symm.trans (h3 y).2⟩

end PlanarDrift.KilledAux
