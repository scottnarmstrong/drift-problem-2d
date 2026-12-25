module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Bg.Prob.ExpHolder
public import PlanarDrift.Proofs.Bg.Prob.ExpJensen
public import PlanarDrift.Proofs.Density.AssemblyNeighbors
public import PlanarDrift.Proofs.Density.TileSums.Centre
public import PlanarDrift.Proofs.Good.RatiosA.Density
public import PlanarDrift.Proofs.Model.Drift.Sigma
public import PlanarDrift.Proofs.Density.Suprema.Affine

/-! Target `Density.TileMoment.Stmt` (Lemma 9.5, first part, §9.2, proof §9.2): the
moments of the local term `Γ_a^F`. The exponential moment of `|Γ_a^F|` is at most `e^L` with `L` of
order `1 + log h`; the moments follow from `t^q ≤ 2^q (L^q + q! e^{t-L})`, which takes the place of
Jensen's inequality for a concave function. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensTiles

/-- Moments from an exponential moment. -/
lemma lintegral_pow_le_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp |X ω|) ∂P ≤ ENNReal.ofReal (Real.exp L)) (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * p)) ∂P ≤
      ENNReal.ofReal (2 ^ (2 * p) * (1 + (2 * p).factorial) * L ^ (2 * p)) := by
  set q := 2 * p with hq
  have hpt : ∀ ω, X ω ^ q ≤ 2 ^ q * L ^ q + 2 ^ q * q.factorial * Real.exp (-L) *
      Real.exp |X ω| := fun ω => by
    have h1 : X ω ^ q = |X ω| ^ q := by rw [hq, pow_mul, pow_mul, sq_abs]
    rw [h1]
    rcases le_total |X ω| (2 * L) with ht | ht
    · calc |X ω| ^ q ≤ (2 * L) ^ q := by gcongr
        _ = 2 ^ q * L ^ q := mul_pow _ _ _
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h2 : 0 ≤ |X ω| - L := by linarith
      have h3 := Real.pow_div_factorial_le_exp (|X ω| - L) h2 q
      rw [div_le_iff₀ (by positivity)] at h3
      calc |X ω| ^ q ≤ (2 * (|X ω| - L)) ^ q := by gcongr; linarith
        _ = 2 ^ q * (|X ω| - L) ^ q := mul_pow _ _ _
        _ ≤ 2 ^ q * (Real.exp (|X ω| - L) * q.factorial) := by gcongr
        _ = 2 ^ q * q.factorial * Real.exp (-L) * Real.exp |X ω| := by
            rw [sub_eq_neg_add, Real.exp_add]; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (2 ^ q * L ^ q) +
          ENNReal.ofReal (2 ^ q * q.factorial * Real.exp (-L)) *
            ENNReal.ofReal (Real.exp |X ω|)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal (2 ^ q * L ^ q) + ENNReal.ofReal (2 ^ q * q.factorial * Real.exp (-L)) *
          ENNReal.ofReal (Real.exp L) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal (2 ^ q * L ^ q + 2 ^ q * q.factorial) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), mul_assoc _ (Real.exp (-L)), ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ L ^ q := one_le_pow₀ hL
        have h2 : (0 : ℝ) ≤ 2 ^ q * q.factorial := by positivity
        nlinarith

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η h C₀ : ℝ}

lemma lintegral_exp_stepSum (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hh : 0 < h)
    (hN : NeighborBound μ η C₀ 96 h) (a y : Plane) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (2 * stepSum η h a y b)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₀ * 96)) := by
  have hr : 0 < h / 16 := by positivity
  set D : (Fin 2 → Fin 16) × Fin 48 → Drift → ℝ := fun q b => neighborSup η b (h / 16)
    (y + ((q.2 : ℕ) * (h / 16)) • stepVec h a q.1 y) (stepVec h a q.1 y) with hD
  have hDm : ∀ q, Measurable (D q) := fun q =>
    ((hS.2.2.2 η (h / 16) hη hr).1 _ _ (abs_stepVec_le hh a q.1 y)).mono
      (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  have hcard : Fintype.card ((Fin 2 → Fin 16) × Fin 48) = 12288 := by simp
  have h1 := Bg.ExpHolder.proof Drift _ μ Finset.univ (fun q b => 2 * (((16 : ℝ) ^ 2)⁻¹ * D q b))
    (fun _ => 1 / 12288) (fun q _ => (((hDm q).const_mul _).const_mul _).aemeasurable)
    (fun _ _ => by norm_num) (by rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num)
  have h2 : ∀ q, ∫⁻ b, ENNReal.ofReal (Real.exp (2 * (((16 : ℝ) ^ 2)⁻¹ * D q b) /
      (1 / 12288))) ∂μ ≤ ENNReal.ofReal (Real.exp (C₀ * 96)) := fun q => by
    refine le_trans (le_of_eq (lintegral_congr fun b => ?_)) (hN (h / 16) hr (by linarith)
      (y + ((q.2 : ℕ) * (h / 16)) • stepVec h a q.1 y) _ (abs_stepVec_le hh a q.1 y))
    have e : ∀ x : ℝ, 2 * (((16 : ℝ) ^ 2)⁻¹ * x) / (1 / 12288) = 96 * x := fun x => by ring
    rw [e]
  calc _ = ∫⁻ b, ENNReal.ofReal (Real.exp (∑ q, 2 * (((16 : ℝ) ^ 2)⁻¹ * D q b))) ∂μ := by
        simp only [stepSum, Finset.mul_sum, hD]
    _ ≤ _ := h1
    _ ≤ ∏ _q : (Fin 2 → Fin 16) × Fin 48,
          ENNReal.ofReal (Real.exp (C₀ * 96)) ^ (1 / 12288 : ℝ) :=
        Finset.prod_le_prod fun q _ => ENNReal.rpow_le_rpow (h2 q) (by norm_num)
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, hcard, ← ENNReal.rpow_mul_natCast]
        norm_num

private lemma measurable_stepSum_left (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hh : 0 < h)
    (a : Plane) (b : Drift) : Measurable fun y => stepSum η h a y b := by
  have h1 : Measurable fun y : Plane => (y, b) := measurable_prodMk_right
  have h2 := (measurable_stepSum hS hη hh a).comp h1
  simp only [Function.comp_def] at h2
  exact h2

private lemma stepSum_nonneg (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hh : 0 < h)
    (a y : Plane) (b : Drift) : 0 ≤ stepSum η h a y b := by
  rw [stepSum]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (by positivity)
    (hS.1 η (h / 16) b _ _ hη (by positivity) b.measurable_coe b.norm_value_le
      (abs_stepVec_le hh a q.1 y)).1

private lemma stepSum_le (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hh : 0 < h) (a : Plane) :
    ∃ C, ∀ (y : Plane) (b : Drift), stepSum η h a y b ≤ C := by
  obtain ⟨C, hC⟩ := hS.2.1 (η * (h / 16))
  refine ⟨∑ _q : (Fin 2 → Fin 16) × Fin 48, ((16 : ℝ) ^ 2)⁻¹ * C, fun y b => ?_⟩
  rw [stepSum]
  refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hC η (h / 16) b _ _ hη (by positivity) le_rfl b.measurable_coe b.norm_value_le
    (abs_stepVec_le hh a q.1 y)

lemma integrable_stepSum (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hh : 0 < h) (a : Plane)
    (b : Drift) (ν : Measure Plane) [IsFiniteMeasure ν] :
    Integrable (fun y => stepSum η h a y b) ν := by
  obtain ⟨C, hC⟩ := stepSum_le hS hη hh a
  refine Integrable.of_bound (measurable_stepSum_left hS hη hh a b).aestronglyMeasurable C
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (stepSum_nonneg hS hη hh a y b)]
  exact hC y b

/-- The average of `stepSum` over the annulus around `x`. -/
@[expose] noncomputable def ringStep (η h : ℝ) (a x : Plane) (b : Drift) : ℝ :=
  ∫ y, ringDensity h (y - x) * stepSum η h a y b

lemma measurable_ringStep (hG : Good.RingDensity.Stmt) (hS : Density.NeighborSup.Stmt)
    (hη : 0 ≤ η) (hh : 0 < h) (a : Plane) :
    Measurable fun q : Plane × Drift => ringStep η h a q.1 q.2 := by
  have h1 : Measurable fun p : (Plane × Drift) × Plane =>
      ringDensity h (p.2 - p.1.1) * stepSum η h a p.2 p.1.2 := by
    have h2 := (measurable_stepSum hS hη hh a).comp
      (measurable_snd.prodMk (measurable_fst.snd) :
        Measurable fun p : (Plane × Drift) × Plane => (p.2, p.1.2))
    simp only [Function.comp_def] at h2
    exact ((continuous_ring hG hh).measurable.comp (measurable_snd.sub measurable_fst.fst)).mul h2
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma lintegral_exp_ringStep (hG : Good.RingDensity.Stmt) (hS : Density.NeighborSup.Stmt)
    (hη : 0 ≤ η) (hh : 0 < h) (hN : NeighborBound μ η C₀ 96 h) (a x : Plane) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (2 * ringStep η h a x b)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₀ * 96)) := by
  have := isProbabilityMeasure_ringMeasure hG hh x
  have hm : Measurable fun q : Drift × Plane => 2 * stepSum η h a q.2 q.1 := by
    have h1 := (measurable_stepSum hS hη hh a).comp (measurable_swap (α := Drift) (β := Plane))
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] at h1
    exact h1.const_mul 2
  have h1 := Bg.ExpJensen.proof Drift Plane μ (ringMeasure h x) (fun b y => 2 * stepSum η h a y b)
    hm (.of_forall fun b => (integrable_stepSum hS hη hh a b _).const_mul 2)
  have e : ∀ b, 2 * ringStep η h a x b = ∫ y, 2 * stepSum η h a y b ∂ringMeasure h x := fun b => by
    rw [integral_const_mul, integral_ringMeasure hG hh, ringStep]
  simp only [e]
  refine h1.trans ((lintegral_mono fun y => lintegral_exp_stepSum hS hη hh hN a y).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

lemma abs_ringLogMean_sub_le (hG : Good.RingDensity.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) (hη : 0 ≤ η) (hh : 0 < h) {a x : Plane}
    (hx : dist x a < h) {b : Drift} {w : Plane → ℝ} (hw : w ∈ posSols η b (ball a (8 * h))) :
    |ringLogMean h x w - logMean h a w| ≤ ringStep η h a x b := by
  have := isProbabilityMeasure_ringMeasure hG hh x
  have hae : ∀ᵐ y ∂ringMeasure h x, dist y a < 2 * h :=
    (ae_ringMeasure hG hh x).mono fun y hy => by
      linarith [dist_triangle y x a, mem_ball.1 hy]
  have hB := integrable_stepSum hS hη hh a b (ringMeasure h x)
  have hle : ∀ᵐ y ∂ringMeasure h x,
      ‖logMean (h / 16) y w - logMean h a w‖ ≤ stepSum η h a y b :=
    hae.mono fun y hy => abs_logMean_sub_le_stepSum hS hR hη hh hy hw
  have hm : AEStronglyMeasurable (fun y => logMean (h / 16) y w) (ringMeasure h x) := by
    have hw' := hw
    obtain ⟨⟨p, hp⟩, h0⟩ := hw'
    refine aestronglyMeasurable_logMean isOpen_ball hp.continuousOn h0 (h / 16)
      (S := {y | dist y a < 2 * h}) (fun y hy z hz => ?_) _ hae
    have h1 := dist_le_of_mem_square hz
    have h2 : dist y a < 2 * h := hy
    rw [mem_ball]
    linarith [dist_triangle z y a]
  have hd : Integrable (fun y => logMean (h / 16) y w - logMean h a w) (ringMeasure h x) :=
    hB.mono' (hm.sub aestronglyMeasurable_const) hle
  have hi : Integrable (fun y => logMean (h / 16) y w) (ringMeasure h x) := by
    refine (hd.add (integrable_const (logMean h a w))).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  have e : ringLogMean h x w - logMean h a w =
      ∫ y, (logMean (h / 16) y w - logMean h a w) ∂ringMeasure h x := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_ringMeasure hG hh, ringLogMean]
  rw [e, ringStep, ← integral_ringMeasure hG hh]
  exact norm_integral_le_of_norm_le hB hle

/-- The exponential moment of the local term, §9.2. -/
lemma lintegral_exp_localTerm (hSig : Drift.Sigma.Stmt) (hG : Good.RingDensity.Stmt)
    (hS : Density.NeighborSup.Stmt) (hR : Density.SolutionRules.Stmt)
    (hRS : Density.RingSup.Stmt) (hL : Density.LocalTerm.Stmt) (hη : 0 < η) (hh : 0 < h) {F : ℝ}
    (hF : 8 ≤ F) (hN : NeighborBound μ η C₀ 96 h) {K : ℝ≥0∞}
    (hK : ∀ x, ∫⁻ b, ENNReal.ofReal (Real.exp (2 * centreSup η h (5 * h) x b)) ∂μ ≤ K)
    (a : Plane) :
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp |localTerm η b F h a|) ∂μ ≤
      K + ENNReal.ofReal (Real.exp (C₀ * 96)) := by
  have := isProbabilityMeasure_ringMeasure hG hh a
  set A : Plane × Drift → ℝ := fun q => centreSup η h (5 * h) q.1 q.2 with hA
  set B : Plane × Drift → ℝ := fun q => ringStep η h a q.1 q.2 with hB
  have hAm : Measurable A := measurable_centreSup hSig hR hRS hη.le hh
  have hBm : Measurable B := measurable_ringStep hG hS hη.le hh a
  have hA2 : Measurable fun q => ENNReal.ofReal (Real.exp (2 * A q)) :=
    (hAm.const_mul 2).exp.ennreal_ofReal
  have hB2 : Measurable fun q => ENNReal.ofReal (Real.exp (2 * B q)) :=
    (hBm.const_mul 2).exp.ennreal_ofReal
  have hpt : ∀ b : Drift, ENNReal.ofReal (Real.exp |localTerm η b F h a|) ≤
      ∫⁻ x, (ENNReal.ofReal (Real.exp (2 * A (x, b))) +
        ENNReal.ofReal (Real.exp (2 * B (x, b)))) ∂ringMeasure h a := by
    intro b
    obtain ⟨w, hw, hlw⟩ := hL.2.1 η F h b a hη hF hh b.measurable_coe b.norm_value_le
    have hrule := hR η b b.measurable_coe b.norm_value_le (ball a (F * h)) isOpen_ball
    have h8 : ball a (8 * h) ⊆ ball a (F * h) := ball_subset_ball (by gcongr)
    have hw8 := hrule.2.1 _ h8 isOpen_ball w hw
    obtain ⟨⟨p, hp⟩, h0⟩ := id hw8
    have hcl : closedBall a h ⊆ ball a (8 * h) := closedBall_subset_ball (by linarith)
    rw [hlw]
    refine (exp_abs_logGap_le hG hh a (hp.continuousOn.mono hcl) fun x hx =>
      h0 x (hcl hx)).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_ringMeasure hG hh a] with x hx
    rw [mem_ball] at hx
    have hx5 : ball x (5 * h) ⊆ ball a (F * h) :=
      (ball_subset_ball' (by linarith)).trans h8
    have h1 := le_centreSup hRS hη.le hh x b (hrule.2.1 _ hx5 isOpen_ball w hw)
    have h2 := abs_ringLogMean_sub_le hG hS hR hη.le hh hx hw8
    have h3 := (abs_sub_le (Real.log (w x)) (ringLogMean h x w) (logMean h a w)).trans
      (add_le_add h1 h2)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : |Real.log (w x) - logMean h a w| ≤ max (2 * A (x, b)) (2 * B (x, b)) := by
      simp only [hA, hB]
      rcases le_total (centreSup η h (5 * h) x b) (ringStep η h a x b) with h | h
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
    refine (Real.exp_le_exp.2 h4).trans ?_
    rcases max_choice (2 * A (x, b)) (2 * B (x, b)) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_lintegral_swap (f := fun (b : Drift) (x : Plane) =>
    ENNReal.ofReal (Real.exp (2 * A (x, b))) + ENNReal.ofReal (Real.exp (2 * B (x, b))))
    ((hA2.add hB2).comp measurable_swap).aemeasurable]
  refine (lintegral_mono (g := fun _ => K + ENNReal.ofReal (Real.exp (C₀ * 96)))
    fun x => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hAx : Measurable fun b : Drift => ENNReal.ofReal (Real.exp (2 * A (x, b))) :=
    hA2.comp measurable_prodMk_left
  change ∫⁻ b : Drift, (ENNReal.ofReal (Real.exp (2 * A (x, b))) +
    ENNReal.ofReal (Real.exp (2 * B (x, b)))) ∂μ ≤ _
  rw [lintegral_add_left hAx]
  exact add_le_add (hK x) (lintegral_exp_ringStep hG hS hη.le hh hN a x)

end DensTiles

open DensTiles in
/-- Lemma 9.5, first part, §9.2, for every order `2p`. -/
theorem Density.TileMoment.proof_of (hS : Density.NeighborSup.Stmt)
    (hRS : Density.RingSup.Stmt) (hL : Density.LocalTerm.Stmt)
    (hC : Density.RadialCenter.Stmt) : Density.TileMoment.Stmt := by
  have hSig := Drift.Sigma.proof
  have hG := Good.RingDensity.proof
  have hR := Density.SolutionRules.proof
  intro C₀
  obtain ⟨C, c, hc, hC⟩ := hC C₀
  obtain ⟨α₀, h1α, h96, h2c⟩ : ∃ α₀ : ℝ, 1 ≤ α₀ ∧ 96 ≤ α₀ ∧ 2 / c ≤ α₀ :=
    ⟨max 96 (2 / c), le_max_of_le_left (by norm_num), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 4 * |C| + 96 * |C₀| + 1 := ⟨_, rfl⟩
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂]; linarith [abs_nonneg C, abs_nonneg C₀]
  refine ⟨α₀, h1α, fun p => ⟨2 ^ (2 * p) * (1 + (2 * p).factorial) * C₂ ^ (2 * p),
    fun μ _ Q hμ η F h a hη hη1 hF hh hN => ?_⟩⟩
  have hh0 : 0 < h := by linarith
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  have hN96 : NeighborBound μ η C₀ 96 h :=
    NeighborBound.mono hS hη.le (by norm_num) h96 le_rfl hN
  -- the octaves
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hh (by norm_num : (1 : ℝ) < 2)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hs : 2 ^ m * (h / 2 ^ m) = h := by field_simp
  have hmlog : (m : ℝ) + 1 ≤ 2 * (1 + Real.log h) := by
    have h1 := Real.log_le_log h2m hm1
    rw [Real.log_pow] at h1
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [Real.log_two_gt_d9]
  have hK : ∀ x, ∫⁻ b, ENNReal.ofReal (Real.exp (2 * centreSup η h (5 * h) x b)) ∂μ ≤
      ENNReal.ofReal (Real.exp (4 * |C| * (1 + Real.log h))) := fun x => by
    have h1 := hC μ Q hμ η α₀ (h / 2 ^ m) (5 * h) m x hη.le hη1 h1α ((one_le_div h2m).2 hm1)
      ((div_le_iff₀ h2m).2 (by rw [pow_succ] at hm2; linarith)) (by linarith)
      (by rw [hs]; linarith) (by rw [hs]; exact hN) 2 (by norm_num)
      (by rwa [div_le_iff₀' hc] at h2c)
    rw [hs] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    calc C * 2 * (m + 1) ≤ |C| * 2 * (2 * (1 + Real.log h)) := by
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  have hL1 : 1 ≤ C₂ * (1 + Real.log h) := by nlinarith
  have hexp : ∫⁻ b : Drift, ENNReal.ofReal (Real.exp |localTerm η b F h a|) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₂ * (1 + Real.log h))) := by
    refine (lintegral_exp_localTerm hSig hG hS hR hRS hL hη hh0 hF hN96 hK a).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    set E := Real.exp ((4 * |C| + 96 * |C₀|) * (1 + Real.log h)) with hE
    have h1 : Real.exp (4 * |C| * (1 + Real.log h)) ≤ E := by
      rw [hE]; gcongr; linarith [abs_nonneg C₀]
    have h2 : Real.exp (C₀ * 96) ≤ E := by
      rw [hE, Real.exp_le_exp]
      have := le_abs_self C₀
      nlinarith [abs_nonneg C, abs_nonneg C₀, mul_nonneg (abs_nonneg C₀) hlog,
        mul_nonneg (abs_nonneg C) hlog]
    have h3 : 2 ≤ Real.exp (1 + Real.log h) := by
      linarith [Real.add_one_le_exp (1 + Real.log h)]
    calc _ ≤ E * 2 := by linarith
      _ ≤ E * Real.exp (1 + Real.log h) := by gcongr
      _ = _ := by rw [hE, ← Real.exp_add, hC₂]; congr 1; ring
  refine (lintegral_pow_le_of_exp _ hL1 hexp p).trans (le_of_eq ?_)
  rw [mul_pow, ← mul_assoc]

end PlanarDrift
