module

public import PlanarDrift.Proofs.Density.Shell.Mean
public import PlanarDrift.Proofs.Density.Shell.Weight
public import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Assertion (v) of the event in the proof of Proposition 9.7, §9.3: the average of the local
terms against `ν` is at most `g^{1/2}` outside an event with a small probability. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensShell

/-- A random function with bounded second moments is integrable for almost every drift. -/
lemma ae_integrable {μ : Measure Drift} [IsProbabilityMeasure μ] {κ : Measure Plane}
    [IsFiniteMeasure κ] {G : Drift → Plane → ℝ} {K : ℝ}
    (hG : Measurable fun q : Drift × Plane => G q.1 q.2)
    (hK : ∀ a, ∫⁻ b, ENNReal.ofReal (G b a ^ 2) ∂μ ≤ ENNReal.ofReal K) :
    ∀ᵐ b ∂μ, Integrable (G b) κ := by
  have h : Integrable (fun q : Drift × Plane => G q.1 q.2) (μ.prod κ) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hG.enorm.aemeasurable]
    calc _ ≤ ∫⁻ _ : Plane, (1 + ENNReal.ofReal K) ∂κ := by
          refine lintegral_mono fun a => ?_
          have hm : Measurable fun b => ENNReal.ofReal (G b a ^ 2) :=
            ((measurable_slice hG a).pow_const 2).ennreal_ofReal
          calc _ ≤ ∫⁻ b, (1 + ENNReal.ofReal (G b a ^ 2)) ∂μ := by
                refine lintegral_mono fun b => ?_
                rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
                  ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← sq_abs]
                nlinarith [sq_nonneg (|G b a| - 1)]
            _ ≤ _ := by
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
                gcongr
                exact hK a
      _ < ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  exact h.prod_right_ae

/-- Markov's inequality for a moment of order `2p`. -/
lemma measure_lt_le {μ : Measure Drift} {X : Drift → ℝ} (hX : Measurable X) {ε K : ℝ} (hε : 0 < ε)
    (p : ℕ) (hK : ∫⁻ b, ENNReal.ofReal (X b ^ (2 * p)) ∂μ ≤ ENNReal.ofReal K) :
    μ {b | ε < |X b|} ≤ ENNReal.ofReal ((ε ^ (2 * p))⁻¹ * K) := by
  have h := mul_meas_ge_le_lintegral (μ := μ) (hX.pow_const (2 * p)).ennreal_ofReal
    (ENNReal.ofReal (ε ^ (2 * p)))
  have h1 : {b | ε < |X b|} ⊆
      {b | ENNReal.ofReal (ε ^ (2 * p)) ≤ ENNReal.ofReal (X b ^ (2 * p))} := fun b hb => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← (even_two_mul p).pow_abs (X b)]
    exact pow_le_pow_left₀ hε.le (le_of_lt hb) _
  have hpos : 0 < ε ^ (2 * p) := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hpos, mul_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_right (measure_mono h1) _).trans (h.trans hK)

/-- The law with the density `ν_t`. -/
noncomputable def ringLaw (t h : ℝ) : Measure Plane :=
  volume.withDensity fun a => ENNReal.ofReal (ringAverage t h a)

lemma integral_ringLaw {t h : ℝ} (hc : Continuous (ringAverage t h))
    (h0 : ∀ a, 0 ≤ ringAverage t h a) (f : Plane → ℝ) :
    ∫ a, f a ∂ringLaw t h = ∫ a, ringAverage t h a * f a := by
  rw [ringLaw, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

lemma integrable_ringLaw {t h : ℝ} (hc : Continuous (ringAverage t h))
    (h0 : ∀ a, 0 ≤ ringAverage t h a) {f : Plane → ℝ} (hf : Integrable f (ringLaw t h)) :
    Integrable fun a => ringAverage t h a * f a := by
  have h := (integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).1 hf
  simpa only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul] using h

/-- The law `ν_t` is a probability with bounded support and small masses of squares. -/
lemma ringLaw_spec {C t h : ℝ} (ht : 0 < t)
    (h0 : ∀ a, 0 ≤ ringAverage t h a) (h1 : ∫ a, ringAverage t h a = 1)
    (hC : ∀ a, ringAverage t h a ≤ C * (t ^ 2)⁻¹) (hC0 : 0 ≤ C)
    (hs : ∀ a, ringAverage t h a ≠ 0 → 9 / 20 * t < ‖a‖ ∧ ‖a‖ < 21 / 20 * t) :
    IsProbabilityMeasure (ringLaw t h) ∧ (∃ D : ℝ, ringLaw t h (ball 0 D)ᶜ = 0) ∧
      ∀ (z : Plane) (l l' : ℝ), 0 < l' → l < l' →
        ringLaw t h {x | ∀ i, |x i - z i| ≤ l / 2} ≤ ENNReal.ofReal (C * (l' / t) ^ 2) := by
  have hi : Integrable (ringAverage t h) := by
    by_contra h; rw [integral_undef h] at h1; norm_num at h1
  refine ⟨⟨?_⟩, ⟨21 / 20 * t, ?_⟩, fun z l l' hl hll => ?_⟩
  · rw [ringLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0), h1, ENNReal.ofReal_one]
  · rw [ringLaw, withDensity_apply _ measurableSet_ball.compl]
    refine setLIntegral_eq_zero measurableSet_ball.compl fun a ha => ?_
    have : ringAverage t h a = 0 := by
      by_contra h
      exact ha (by rw [mem_ball, dist_zero_right]; exact (hs a h).2)
    simp [this]
  · have hsub : {x : Plane | ∀ i, |x i - z i| ≤ l / 2} ⊆ openSquare z l' := fun x hx i =>
      (hx i).trans_lt (by linarith)
    refine (measure_mono hsub).trans ?_
    rw [ringLaw, withDensity_apply _ (NormsGrid.measurableSet_openSquare _ _)]
    calc _ ≤ ∫⁻ _ in openSquare z l', ENNReal.ofReal (C * (t ^ 2)⁻¹) :=
          lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hC a)
      _ = ENNReal.ofReal (C * (t ^ 2)⁻¹) * volume (openSquare z l') := setLIntegral_const _ _
      _ = _ := by
          have h3 : volume (openSquare z l') = ENNReal.ofReal (l' ^ 2) := by
            rw [← Hoelder.volume_real_openSquare z hl.le, Measure.real,
              ENNReal.ofReal_toReal (Spaces.volume_openSquare_ne_top z l')]
          rw [h3, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow]; ring

/-- The mean of a function which commutes with shifts is periodic. -/
lemma mean_periodic {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) {G : Drift → Plane → ℝ}
    (hG : Measurable fun q : Drift × Plane => G q.1 q.2)
    (hs : ∀ (b : Drift) (z a : Plane), G (Drift.shift z b) a = G b (a + z)) (a : Plane)
    (z : Fin 2 → ℤ) : ∫ b, G b (a + latticePoint z) ∂μ = ∫ b, G b a ∂μ := by
  rw [← integral_shift hμ z (F := fun b => G b a) (measurable_slice hG a)]
  simp only [hs]

/-- One of the two parts of (v): the centered average against `ν_t`. -/
lemma centered_bound {μ : Measure Drift} {κ : Measure Plane}
    [IsProbabilityMeasure κ] {G : Drift → Plane → ℝ} {m : Plane → ℝ} {B g ε : ℝ} (p : ℕ)
    (hG : Measurable fun q : Drift × Plane => G q.1 q.2) (hm : Measurable m) (hg : 0 < g)
    (hε : ε = g ^ (1 / 2 : ℝ) / 3)
    (hK : ∫⁻ b, ENNReal.ofReal ((∫ a, (G b a - m a) ∂κ) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (B * g ^ (2 * p))) :
    μ {b | ε < |∫ a, (G b a - m a) ∂κ|} ≤ ENNReal.ofReal (9 ^ p * B * g ^ p) := by
  have hX : Measurable fun b => ∫ a, (G b a - m a) ∂κ :=
    (StronglyMeasurable.integral_prod_right (ν := κ)
      (f := fun (b : Drift) (a : Plane) => G b a - m a)
      (Measurable.stronglyMeasurable (hG.sub (hm.comp measurable_snd)))).measurable
  have hε0 : 0 < ε := by rw [hε]; positivity
  refine (measure_lt_le hX hε0 p hK).trans_eq ?_
  congr 1
  have h1 : ε ^ (2 * p) = (9 ^ p)⁻¹ * g ^ p := by
    rw [hε, pow_mul, div_pow, ← Real.rpow_mul_natCast hg.le, div_pow]
    norm_num
    rw [div_eq_inv_mul]
  rw [h1, two_mul p, pow_add]
  field_simp

/-- (v) for one shell: from the second moments, the moments of the centered averages and the
bound of the mean. -/
lemma mean_split {μ : Measure Drift} [IsProbabilityMeasure μ] {κ κ' : Measure Plane}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] {ρ ρ' : Plane → ℝ} {G : Drift → Plane → ℝ}
    {m : Plane → ℝ} {K M ε : ℝ} (hG : Measurable fun q : Drift × Plane => G q.1 q.2)
    (hK : ∀ a, ∫⁻ b, ENNReal.ofReal (G b a ^ 2) ∂μ ≤ ENNReal.ofReal K) (hm : Measurable m)
    (hM : ∀ a, |m a| ≤ M)
    (e : ∀ f : Plane → ℝ, ∫ a, f a ∂κ = ∫ a, ρ a * f a)
    (e' : ∀ f : Plane → ℝ, ∫ a, f a ∂κ' = ∫ a, ρ' a * f a)
    (i : ∀ f : Plane → ℝ, Integrable f κ → Integrable fun a => ρ a * f a)
    (i' : ∀ f : Plane → ℝ, Integrable f κ' → Integrable fun a => ρ' a * f a)
    (hmean : |∫ a, (ρ a - ρ' a) * m a| ≤ ε) :
    μ {b | ¬|∫ a, (ρ a - ρ' a) * G b a| ≤ 3 * ε} ≤
      μ {b | ε < |∫ a, (G b a - m a) ∂κ|} + μ {b | ε < |∫ a, (G b a - m a) ∂κ'|} := by
  have im : Integrable m κ := .of_bound hm.aestronglyMeasurable M (.of_forall hM)
  have im' : Integrable m κ' := .of_bound hm.aestronglyMeasurable M (.of_forall hM)
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [ae_integrable (κ := κ) hG hK, ae_integrable (κ := κ') hG hK] with b h1 h2 hb
  by_contra h
  have h3 := not_or.1 h
  have h4 : |∫ a, (G b a - m a) ∂κ| ≤ ε := not_lt.1 h3.1
  have h5 : |∫ a, (G b a - m a) ∂κ'| ≤ ε := not_lt.1 h3.2
  rw [integral_sub h1 im, e, e] at h4
  rw [integral_sub h2 im', e', e'] at h5
  simp only [sub_mul] at hmean
  rw [integral_sub (i _ im) (i' _ im')] at hmean
  refine hb ?_
  simp only [sub_mul]
  rw [integral_sub (i _ h1) (i' _ h2)]
  rw [abs_le] at *
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hmean.1, hmean.2]

/-- Assertion (v) of the event. -/
theorem exists_mean (hC : Density.Coupling.Stmt) (hM : Density.CouplingLength.Stmt)
    (hW : Density.ShellWeight.Stmt) (hL : Density.LocalTerm.Stmt)
    (hT : Density.TileMoment.Stmt) (hTA : Density.TileAverage.Stmt) (hN : Density.Neighbors.Stmt)
    (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ) (hμ : IsDriftLaw μ Q) :
    ∃ P₀ : ℝ, ∀ n : ℕ, UnderInduction μ Q P₀ fun _ _ η R => ∀ j : ℕ,
      (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ≤ R →
        μ {b : Drift | ¬|∫ a, shellWeight η Q j a *
          localTerm η b (shellFactor η Q j) (shellTile η Q j) a| ≤
            shellCoupling η Q j ^ (1 / 2 : ℝ)} ≤ ENNReal.ofReal (shellCoupling η Q j ^ n) := by
  have hQ := hμ.nondegenerate
  obtain ⟨γ, hγ, H⟩ := exists_comparable hC hM
  obtain ⟨C₀, P₀, -, hN⟩ := hN μ Q hμ
  obtain ⟨α₁, hα₁, hT⟩ := hT C₀
  obtain ⟨α₂, hα₂, hTA⟩ := hTA C₀
  obtain ⟨C₁, hT⟩ := hT 1
  obtain ⟨Cp, hCp, hper⟩ := exists_periodic hW
  obtain ⟨Cw, hw⟩ := hW
  refine ⟨P₀, fun n => ?_⟩
  obtain ⟨C₂, hTA⟩ := hTA (n + 2) (by omega)
  set A := |C₁| with hA
  set D := |Cw| with hD
  set B := |C₂| * (100 * D) ^ (n + 2) with hB
  have hA0 : 0 ≤ A := abs_nonneg _
  have hD0 : 0 ≤ D := abs_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) hD0) _)
  have hsm : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ γ ∧ 3 * (Cp * √(4 * A)) * g ^ (1 : ℝ) ≤ 1 ∧
      2 * (9 ^ (n + 2) * B) * g ^ (1 : ℝ) ≤ 1 :=
    (eventually_le hγ).and ((eventually_const_mul_rpow_le _ one_pos one_pos).and
      (eventually_const_mul_rpow_le _ one_pos one_pos))
  refine ((((hN α₁ hα₁).and (hN α₂ hα₂)).and
    (UnderInduction.of_eventually (P₀ := P₀) hQ hsm)).and
      (UnderInduction.of_small (P₀ := P₀) one_pos)).mono (by simp) ?_
  rintro Cst P η R - hη hR1 ⟨⟨⟨hN₁, hN₂⟩, hsm⟩, hη1⟩ j hj
  have H := H η Q hη hQ (hsm 1).2.1
  obtain ⟨-, -, s1, s2⟩ := hsm (shellRadius η Q j)
  change 3 * (Cp * √(4 * A)) * shellCoupling η Q j ^ (1 : ℝ) ≤ 1 at s1
  change 2 * (9 ^ (n + 2) * B) * shellCoupling η Q j ^ (1 : ℝ) ≤ 1 at s2
  rw [Real.rpow_one] at s1 s2
  have hg := H.coupling_pos j
  have hgs := H.coupling_small j
  have hF := H.factor_large j
  have hh := H.one_le_tile j
  have hh0 := H.tile_pos j
  have hr := one_le_shellRadius η Q j
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  have hr' := one_le_shellRadius η Q (j + 1)
  have near : ∀ α, NeighborBound μ η C₀ α R → NeighborBound μ η C₀ α (shellTile η Q j) :=
    fun α h r h0 h1 => h r h0 (h1.trans ((H.tile_le j).trans (hrr.trans
      ((H.radius_le_top j).trans hj))))
  have hlog := H.log_tile_le hC hη hQ j
  have hlog0 := Real.log_nonneg hh
  have hK : ∀ a, ∫⁻ b : Drift, ENNReal.ofReal
      (localTerm η b (shellFactor η Q j) (shellTile η Q j) a ^ 2) ∂μ ≤
        ENNReal.ofReal (4 * A * (shellCoupling η Q j ^ 2)⁻¹) := fun a => by
    have h1 := hT μ Q hμ η _ _ a hη hη1 hF hh (near _ hN₁)
    rw [mul_one] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ A * (2 * (shellCoupling η Q j)⁻¹) ^ 2 :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith only [hlog0]) hlog 2)
            (sq_nonneg _) hA0
      _ = _ := by rw [mul_pow, inv_pow]; ring
  have hGm := measurable_localTerm hL hη hF hh0
  obtain ⟨w1, w2, w3, -⟩ := H.weight ⟨Cw, hw⟩ j
  obtain ⟨-, -, m3, m4, -⟩ := average_moments
    (G := fun (b : Drift) a => localTerm η b (shellFactor η Q j) (shellTile η Q j) a)
    w2 w1.measurable w3 hGm
    (mul_nonneg (mul_nonneg (by norm_num) hA0) (inv_nonneg.2 (sq_nonneg _))) hK
  have hmean := hper η Q H j _ _ m3 m4 fun a z => mean_periodic hμ
    (G := fun (b : Drift) a => localTerm η b (shellFactor η Q j) (shellTile η Q j) a) hGm
    (fun b z a => hL.2.2.1 η _ _ b a z) a z
  have hε : Cp * shellCoupling η Q j ^ 10 * √(4 * A * (shellCoupling η Q j ^ 2)⁻¹) ≤
      shellCoupling η Q j ^ (1 / 2 : ℝ) / 3 := by
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) hA0), Real.sqrt_inv, Real.sqrt_sq hg.le]
    have hK0 : 0 ≤ Cp * √(4 * A) := mul_nonneg hCp (Real.sqrt_nonneg _)
    have h1 : shellCoupling η Q j ≤ shellCoupling η Q j ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (shellCoupling η Q j)]
      exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith) (by norm_num)
    have h2 : shellCoupling η Q j ^ 9 ≤ shellCoupling η Q j ^ 2 :=
      pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
    calc _ = Cp * √(4 * A) * shellCoupling η Q j ^ 9 := by
          linear_combination (Cp * √(4 * A) * shellCoupling η Q j ^ 9) * mul_inv_cancel₀ hg.ne'
      _ ≤ Cp * √(4 * A) * shellCoupling η Q j ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 3 * (Cp * √(4 * A)) * shellCoupling η Q j * shellCoupling η Q j / 3 := by ring
      _ ≤ 1 * shellCoupling η Q j / 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right s1 hg.le) (by norm_num)
      _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_right h1 (by norm_num)
  obtain ⟨⟨k, hk, ek⟩, k', hk', ek'⟩ := H.multiples j
  have hF0 : 0 < shellFactor η Q j := by linarith
  have part : ∀ (t : ℝ) (k : ℕ), 1 ≤ k → t = 16 * k * shellTile η Q j → shellRadius η Q j ≤ t →
      Continuous (ringAverage t (shellTile η Q j)) ∧
      (∀ a, 0 ≤ ringAverage t (shellTile η Q j) a) ∧
      IsProbabilityMeasure (ringLaw t (shellTile η Q j)) ∧
      μ {b : Drift | shellCoupling η Q j ^ (1 / 2 : ℝ) / 3 < |∫ a,
        (localTerm η b (shellFactor η Q j) (shellTile η Q j) a - ∫ b' : Drift,
          localTerm η b' (shellFactor η Q j) (shellTile η Q j) a ∂μ)
            ∂ringLaw t (shellTile η Q j)|} ≤
        ENNReal.ofReal (9 ^ (n + 2) * B * shellCoupling η Q j ^ (n + 2)) := fun t k hk ek hrt => by
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := hw _ _ k hh0 hk ek
    have ht : 0 < t := by linarith
    obtain ⟨q1, q2, q3⟩ := ringLaw_spec (C := D) ht a2 a3 (fun a => (a4 a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 (sq_nonneg _)))) hD0 a5
    refine ⟨a1, a2, q1, ?_⟩
    refine centered_bound (G := fun (b : Drift) a =>
      localTerm η b (shellFactor η Q j) (shellTile η Q j) a) (n + 2) hGm m3 hg rfl ?_
    have hside : 5 * shellFactor η Q j * shellTile η Q j / t ≤ 5 * shellCoupling η Q j ^ 2 := by
      rw [div_le_iff₀ ht, shellFactor, rpow_neg_two hg]
      calc _ ≤ 5 * (shellCoupling η Q j ^ 2)⁻¹ * (shellCoupling η Q j ^ 4 * shellRadius η Q j) :=
            mul_le_mul_of_nonneg_left (H.tile j).2.2
              (mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg _)))
        _ = 5 * shellCoupling η Q j ^ 2 * shellRadius η Q j := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hrt (mul_nonneg (by norm_num) (sq_nonneg _))
    have hFh : 1 < shellFactor η Q j * shellTile η Q j :=
      lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right hF0.le hh)
    refine (hTA μ Q hμ η _ _ hη hη1 hF hh (near _ hN₂) (ringLaw t (shellTile η Q j))
      (D * (5 * shellCoupling η Q j ^ 2) ^ 2) q2 (mul_nonneg hD0 (sq_nonneg _)) fun z =>
        (q3 z _ (5 * shellFactor η Q j * shellTile η Q j)
          (mul_pos (mul_pos (by norm_num) hF0) hh0) (by linarith only [hFh])).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF0.le) hh0.le) ht.le) hside 2)
              hD0))).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ |C₂| * ((2 * (shellCoupling η Q j)⁻¹) ^ 2 *
          (D * (5 * shellCoupling η Q j ^ 2) ^ 2)) ^ (n + 2) :=
          mul_le_mul (le_abs_self _)
            (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (mul_nonneg hD0 (sq_nonneg _)))
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hlog0]) hlog 2)
                (mul_nonneg hD0 (sq_nonneg _))) _)
            (pow_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hD0 (sq_nonneg _))) _) (abs_nonneg _)
      _ = |C₂| * (100 * D * shellCoupling η Q j ^ 2) ^ (n + 2) := by
          congr 2; field_simp; ring
      _ = B * shellCoupling η Q j ^ (2 * (n + 2)) := by rw [mul_pow, ← pow_mul, hB]; ring
  obtain ⟨a1, a2, a3, a4⟩ := part _ k hk ek le_rfl
  obtain ⟨b1, b2, b3, b4⟩ := part _ k' hk' ek' hrr
  have fin := mean_split (μ := μ) (κ := ringLaw (shellRadius η Q j) (shellTile η Q j))
    (κ' := ringLaw (shellRadius η Q (j + 1)) (shellTile η Q j))
    (G := fun (b : Drift) a => localTerm η b (shellFactor η Q j) (shellTile η Q j) a)
    hGm hK m3 m4 (integral_ringLaw a1 a2) (integral_ringLaw b1 b2)
    (fun f => integrable_ringLaw a1 a2) (fun f => integrable_ringLaw b1 b2) (hmean.trans hε)
  rw [mul_div_cancel₀ _ (three_ne_zero' ℝ)] at fin
  refine fin.trans ((add_le_add a4 b4).trans ?_)
  have h9 : 0 ≤ 9 ^ (n + 2) * B * shellCoupling η Q j ^ (n + 2) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hB0) (pow_nonneg hg.le _)
  rw [← ENNReal.ofReal_add h9 h9]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 2 * (9 ^ (n + 2) * B) * shellCoupling η Q j *
        (shellCoupling η Q j * shellCoupling η Q j ^ n) := by ring
    _ ≤ 1 * (1 * shellCoupling η Q j ^ n) :=
        mul_le_mul s2 (mul_le_mul_of_nonneg_right (by linarith only [hgs]) (pow_nonneg hg.le _))
          (mul_nonneg hg.le (pow_nonneg hg.le _)) zero_le_one
    _ = _ := by ring

end DensShell

end PlanarDrift
