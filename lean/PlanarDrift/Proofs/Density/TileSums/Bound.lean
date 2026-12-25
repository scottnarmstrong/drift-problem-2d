module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Density.TileSums.Compare
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Proofs.Density.Suprema.Harnack
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Closing.Density2

/-! Target `Density.TypicalBound.Stmt` (`u.s910.typical.det` with `u.s910.pairs`, §9.2): on the
event `𝒢` the variable `D_r(y, v)` is bounded by a universal constant. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace DensTiles

variable {η r : ℝ} {b : Drift}

/-- Proposition 8.12 with the parameter 8 and given constants. -/
private def AveragesAt (δA CA : ℝ) : Prop :=
  ∀ (η σ r δ : ℝ) (b : Drift) (a : Plane) (S s : ℝ), IsGoodSquare η σ r δ b a S →
      δ ≤ δA → 0 < s → S ∈ Icc (2 * 8 * s) (4 * 8 * s) →
      ∀ w ∈ fluxSols η b (annulus a (s / 8) (8 * s)),
      |Real.log ((∫ x, w x * ringDensity (2 * s) (x - a)) / ∫ x, w x * ringDensity s (x - a))| ≤
        CA * δ ∧
      |Real.log ((∫ x, w x / density η b r x * ringDensity (2 * s) (x - a)) /
        ∫ x, w x / density η b r x * ringDensity s (x - a))| ≤ CA * δ

/-- The conclusion of `exists_harnack` with given constants. -/
private def HarnackAt (δ₁ C : ℝ) : Prop :=
  ∀ (η σ r δ : ℝ) (b : Drift) (x a : Plane) (S s : ℝ),
    IsGoodSquare η σ r δ b x S → δ ≤ δ₁ → r / 8 ≤ s → ball a s ⊆ closedBall x (9 / 25 * S) →
    ∫ y, density η b r y * ringDensity s (y - a) ∈ Icc (1 / 2 : ℝ) 2 ∧
    ∀ w ∈ posSols η b (openSquare x S),
      (∀ y ∈ closedBall x (9 / 25 * S), 0 < density η b r y) ∧
      ∀ y ∈ closedBall x (9 / 25 * S), ∀ y' ∈ closedBall x (9 / 25 * S),
        w y / density η b r y ≤ C * (w y' / density η b r y')

/-- Harnack's inequality at lengths up to `1/η` with a given constant. -/
private def SmallHarnackAt (C₁ : ℝ) : Prop :=
  ∀ (η r : ℝ) (b : Drift) (y : Plane), 0 ≤ η → 0 < r → η * r ≤ 1 →
    ∀ w ∈ posSols η b (ball y (2 * r)), ∀ x ∈ ball y r, ∀ x' ∈ ball y r, w x ≤ C₁ * w x'

/-- One octave: the bound of Proposition 8.12 with the parameter 8 for a solution in a disk. -/
private lemma abs_log_octave_le (hG : Good.RingDensity.Stmt) (hR : Density.SolutionRules.Stmt)
    {δA CA : ℝ}
    (hA : AveragesAt δA CA)
    {σ δ s d : ℝ} {a y : Plane} {w : Plane → ℝ} (hs : 0 < s) (hδ : δ ≤ δA)
    (hg : IsGoodSquare η σ s δ b a (16 * s)) (hw : w ∈ posSols η b (ball y d))
    (hsub : closedBall a (8 * s) ⊆ ball y d) :
    |Real.log (ringMean (2 * s) a w) - Real.log (ringMean s a w)| ≤ CA * δ := by
  obtain ⟨⟨p, hp⟩, h0⟩ := id hw
  have hann : annulus a (s / 8) (8 * s) ⊆ ball y d := fun x hx =>
    hsub (mem_closedBall.2 hx.2.le)
  have hopen : IsOpen (annulus a (s / 8) (8 * s)) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hflux := (hR η b b.measurable_coe b.norm_value_le _ hopen).2.2.2.2.2.2 y d hann w hw
  have h1 := (hA η σ s δ b a (16 * s) s hg hδ hs ⟨by linarith, by linarith⟩ w hflux).1
  have hpos : ∀ t, 0 < t → t ≤ 8 * s → 0 < ringMean t a w := fun t ht hts =>
    ringMean_pos hG ht (hp.continuousOn.mono ((closedBall_subset_closedBall hts).trans hsub))
      fun x hx => h0 x (hsub (closedBall_subset_closedBall hts hx))
  have e : ∀ t, ∫ x, w x * ringDensity t (x - a) = ringMean t a w := fun t => by
    simp only [ringMean, mul_comm]
  rwa [e, e, Real.log_div (hpos _ (by positivity) (by linarith)).ne'
    (hpos s hs (by linarith)).ne'] at h1

/-- The expectations of `Γ_a^F` are periodic, by (P1). -/
lemma integral_localTerm_add (hL : Density.LocalTerm.Stmt) {μ : Measure Drift}
    {Q : ℝ} (hμ : IsDriftLaw μ Q) {F h : ℝ} (hη : 0 < η) (hF : 8 ≤ F) (hh : 0 < h) (a : Plane)
    {u : Plane} (hu : u ∈ range latticePoint) :
    ∫ b : Drift, localTerm η b F h (a + u) ∂μ = ∫ b : Drift, localTerm η b F h a ∂μ := by
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨f, hf⟩ : ∃ f : Drift → ℝ, ∀ b : Drift, f b = localTerm η b F h a := ⟨_, fun _ => rfl⟩
  have hm : Measurable f := by
    have h1 := ((hL.2.2.2 η F h hη hF hh).1 a).mono
      (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
    simpa only [← hf] using h1
  have h1 : ∀ b : Drift, localTerm η b F h (a + latticePoint z) =
      f (Drift.shift (latticePoint z) b) := fun b => by rw [hf, hL.2.2.1]
  have h2 := integral_map (μ := μ) (Drift.continuous_shift (latticePoint z)).measurable.aemeasurable
    (f := f) hm.aestronglyMeasurable
  rw [hμ.stationary z] at h2
  simp only [h1, ← hf, h2]

/-- The averages of a solution over the circles at one centre: from the length `h` to a length of
order `r` by the octaves, and there Harnack's inequality in the large square. -/
private lemma abs_log_centre_le (hG : Good.RingDensity.Stmt) (hR : Density.SolutionRules.Stmt)
    {δA CA δH CH : ℝ} (hCA : 0 ≤ CA) (hCH : 1 ≤ CH) (hAv : AveragesAt δA CA)
    (hH : HarnackAt δH CH) {μ : Measure Drift} {δ₀ δ h : ℝ} {y a : Plane} {N : ℕ}
    {w : Plane → ℝ} (hN : (300 : ℝ) ≤ N) (hr : 300 ≤ r) (hh : h = r / N) (hh0 : 0 < h)
    (hδA : δ ≤ δA) (hδH : δ₀ ≤ δH) (hδ0 : 0 ≤ δ) (hδ : δ * (1 + Real.log N) ≤ 1)
    (hoct : ∀ i : ℕ, 2 ^ (i + 1) * h ≤ r / 4 → IsGoodSquare η
      (runningDiffusivity μ η (2 ^ i * h)) (2 ^ i * h) δ b a (16 * (2 ^ i * h)))
    (hwhole : IsGoodSquare η (runningDiffusivity μ η r) r δ₀ b y (7 * r))
    (ha : dist a y ≤ 9 / 4 * r + 3 / 4) (hw : w ∈ posSols η b (ball y (5 * r))) :
    |Real.log (ringMean h a w) - Real.log (w y / density η b r y)| ≤
      2 * CA + Real.log (2 * CH) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hr0 : 0 < r := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  obtain ⟨⟨p, hp⟩, h0⟩ := id hw
  have hrule := hR η b b.measurable_coe b.norm_value_le (ball y (5 * r)) isOpen_ball
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ N / 4)
    (by norm_num : (1 : ℝ) < 2)
  have h2m : 2 ^ m * h ≤ r / 4 := by
    rw [hh, ← mul_div_assoc, div_le_iff₀ hN0]
    nlinarith
  have h2m' : r / 8 ≤ 2 ^ m * h := by
    rw [hh, ← mul_div_assoc, le_div_iff₀ hN0]
    rw [pow_succ] at hm2
    nlinarith
  have hmlog : (m : ℝ) ≤ 2 * (1 + Real.log N) := by
    have h1 := Real.log_le_log (by positivity) (hm1.trans (by linarith : (N : ℝ) / 4 ≤ N))
    rw [Real.log_pow] at h1
    nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsum1 : ∀ i ≤ m,
      |Real.log (ringMean (2 ^ i * h) a w) - Real.log (ringMean h a w)| ≤ i * (CA * δ) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : 2 ^ (i + 1) * h ≤ r / 4 := le_trans (by gcongr; norm_num) h2m
      have hs0 : 0 < 2 ^ i * h := by positivity
      have h4 := abs_log_octave_le hG hR hAv hs0 hδA (hoct i h2) hw
        (closedBall_subset_ball' (by
          rw [pow_succ] at h2
          linarith))
      rw [← mul_assoc, ← pow_succ'] at h4
      calc _ ≤ _ := abs_sub_le _ (Real.log (ringMean (2 ^ i * h) a w)) _
        _ ≤ CA * δ + i * (CA * δ) := add_le_add h4 h1
        _ = _ := by push_cast; ring
  have hsum2 : |Real.log (ringMean (2 ^ m * h) a w) - Real.log (ringMean h a w)| ≤ 2 * CA := by
    refine (hsum1 m le_rfl).trans ?_
    calc (m : ℝ) * (CA * δ) ≤ 2 * (1 + Real.log N) * (CA * δ) := by gcongr
      _ = 2 * CA * (δ * (1 + Real.log N)) := by ring
      _ ≤ 2 * CA * 1 := by gcongr
      _ = _ := mul_one _
  have hs0 : 0 < 2 ^ m * h := by positivity
  have hsub : closedBall a (2 ^ m * h) ⊆ closedBall y (9 / 25 * (7 * r)) :=
    closedBall_subset_closedBall' (by linarith)
  have hw7 : w ∈ posSols η b (openSquare y (7 * r)) := by
    refine hrule.2.1 _ (fun x hx => ?_) (Norms.isOpen_openSquare _ _) w hw
    -- the corners are at the distance `7r/√2 < 5r`
    have h1 : ‖x - y‖ ^ 2 ≤ 2 * (7 * r / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h2 : ∀ i, ‖(x - y) i‖ ^ 2 ≤ (7 * r / 2) ^ 2 := fun i => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
      linarith [h2 0, h2 1]
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt ?_)
    nlinarith [mul_pos hr0 hr0]
  have hy : y ∈ closedBall y (9 / 25 * (7 * r)) := mem_closedBall_self (by positivity)
  obtain ⟨hi, hH1⟩ := hH η _ r δ₀ b y a (7 * r) (2 ^ m * h) hwhole hδH h2m'
    (ball_subset_closedBall.trans hsub)
  obtain ⟨hρ, hH2⟩ := hH1 w hw7
  have h1 := (abs_log_ringMean_sub_le hG hs0 (ball_subset_closedBall.trans hsub) hCH
    (hp.continuousOn.mono (closedBall_subset_ball' (by linarith))) hi
    (div_pos (h0 y (mem_ball_self (by positivity))) (hρ y hy)) hρ
    (fun z hz => hH2 z hz y hy) fun z hz => hH2 y hy z hz).2
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 hsum2
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- `Γ_a(w)` and its local version, by Harnack's inequality in the square of side `8h`. -/
private lemma abs_logGap_sub_localTerm_le (hL : Density.LocalTerm.Stmt)
    (hR : Density.SolutionRules.Stmt) {δH CH : ℝ} (hCH : 1 ≤ CH) (hH : HarnackAt δH CH)
    {σ δ₀ h : ℝ} {a : Plane} {w : Plane → ℝ} (hη : 0 < η) (hh0 : 0 < h) (hδH : δ₀ ≤ δH)
    (hgood : IsGoodSquare η σ h δ₀ b a (8 * h)) (hw8 : w ∈ posSols η b (ball a (8 * h))) :
    |logGap h a w - localTerm η b 8 h a| ≤ 4 * Real.log CH := by
  have hcl8 : closedBall a h ⊆ ball a (8 * h) := closedBall_subset_ball (by linarith)
  obtain ⟨w', hw', hlw⟩ := hL.2.1 η 8 h b a hη le_rfl hh0 b.measurable_coe b.norm_value_le
  obtain ⟨⟨p', hp'⟩, h0'⟩ := id hw'
  rw [hlw]
  have hsq : openSquare a (8 * h) ⊆ ball a (8 * h) := fun x hx => by
    have := dist_le_of_mem_square hx
    rw [mem_ball]
    linarith
  have hrule8 := hR η b b.measurable_coe b.norm_value_le (ball a (8 * h)) isOpen_ball
  have hin8 : ball a h ⊆ closedBall a (9 / 25 * (8 * h)) := fun x hx => by
    rw [mem_ball] at hx
    rw [mem_closedBall]
    linarith
  have hH1 := (hH η _ h δ₀ b a a (8 * h) h hgood hδH (by linarith) hin8).2
  obtain ⟨hρ, hH2⟩ := hH1 w (hrule8.2.1 _ hsq (Norms.isOpen_openSquare _ _) w hw8)
  obtain ⟨-, hH3⟩ := hH1 w' (hrule8.2.1 _ hsq (Norms.isOpen_openSquare _ _) w' hw')
  have hcont := hw8.1.choose_spec.continuousOn
  exact abs_logGap_sub_le hL hh0 (by linarith) (hcont.mono hcl8)
    (hp'.continuousOn.mono hcl8)
    (fun x hx => ⟨hw8.2 x (hcl8 hx), h0' x (hcl8 hx)⟩) (fun x hx => hρ x (hin8 hx))
    (fun x hx x' hx' => hH2 x (hin8 hx) x' (hin8 hx'))
    fun x hx x' hx' => hH3 x (hin8 hx) x' (hin8 hx')

/-- The sums of the local terms, from the concentration of their averages. -/
private lemma abs_sum_logGap_le (hL : Density.LocalTerm.Stmt) {μ : Measure Drift}
    {Q : ℝ} (hμ : IsDriftLaw μ Q) {h c : ℝ} {N : ℕ} (hN : 0 < N) {A : (Fin 2 → Fin N) → Plane}
    {u : Plane} {w : Plane → ℝ} (hη : 0 < η) (hh0 : 0 < h) (hu : u ∈ range latticePoint)
    (h1 : ∀ k a, a = A k ∨ a = A k + u → |logGap h a w - localTerm η b 8 h a| ≤ c)
    (hT : ∀ x, x = 0 ∨ x = u → |((N : ℝ) ^ 2)⁻¹ * ∑ k, (localTerm η b 8 h (A k + x) -
      ∫ b' : Drift, localTerm η b' 8 h (A k + x) ∂μ)| ≤ 1) :
    |((N : ℝ) ^ 2)⁻¹ * ∑ k, (logGap h (A k) w - logGap h (A k + u) w)| ≤ 2 * c + 2 := by
  obtain ⟨E, hE⟩ : ∃ E : (Fin 2 → Fin N) → ℝ,
      ∀ k, E k = ∫ b' : Drift, localTerm η b' 8 h (A k) ∂μ := ⟨_, fun _ => rfl⟩
  have hEu : ∀ k, ∫ b' : Drift, localTerm η b' 8 h (A k + u) ∂μ = E k := fun k => by
    rw [hE, integral_localTerm_add hL hμ hη le_rfl hh0 _ hu]
  have hm0 : |((N : ℝ) ^ 2)⁻¹ * ∑ k, (localTerm η b 8 h (A k) - E k)| ≤ 1 := by
    have h2 := hT 0 (Or.inl rfl)
    refine le_trans (le_of_eq ?_) h2
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [add_zero, hE]
  have hmu : |((N : ℝ) ^ 2)⁻¹ * ∑ k, (localTerm η b 8 h (A k + u) - E k)| ≤ 1 := by
    have h2 := hT u (Or.inr rfl)
    refine le_trans (le_of_eq ?_) h2
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [← hEu]
  have h2 : |((N : ℝ) ^ 2)⁻¹ * ∑ k, ((logGap h (A k) w - localTerm η b 8 h (A k)) -
      (logGap h (A k + u) w - localTerm η b 8 h (A k + u)))| ≤ 2 * c := by
    refine abs_average_sum_le hN fun k => ?_
    have h2 := abs_le.1 (h1 k _ (Or.inl rfl))
    have h3 := abs_le.1 (h1 k _ (Or.inr rfl))
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have e : ((N : ℝ) ^ 2)⁻¹ * ∑ k, (logGap h (A k) w - logGap h (A k + u) w) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ k, ((logGap h (A k) w - localTerm η b 8 h (A k)) -
        (logGap h (A k + u) w - localTerm η b 8 h (A k + u))) +
      ((N : ℝ) ^ 2)⁻¹ * ∑ k, (localTerm η b 8 h (A k) - E k) -
      ((N : ℝ) ^ 2)⁻¹ * ∑ k, (localTerm η b 8 h (A k + u) - E k) := by
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  have h3 := abs_le.1 h2
  have h4 := abs_le.1 hm0
  have h5 := abs_le.1 hmu
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- The shift from `r v` to the lattice point `u`. -/
private lemma abs_logMean_lattice_le (hR : Density.SolutionRules.Stmt) {C₁ : ℝ} (hC₁1 : 1 ≤ C₁)
    (hsmall : SmallHarnackAt C₁) {y u v : Plane} {w : Plane → ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hr300 : 300 ≤ r) (hv : ‖r • v‖ ≤ 3 / 2 * r) (huvn : ‖u - r • v‖ ≤ 3 / 4)
    (hun : ‖u‖ ≤ 3 / 2 * r + 3 / 4) (hw : w ∈ posSols η b (ball y (5 * r))) :
    |logMean r (y + u) w - logMean r (y + r • v) w| ≤ Real.log C₁ := by
  have hr : 0 < r := by linarith
  obtain ⟨⟨p, hp⟩, h0⟩ := id hw
  have hrule := hR η b b.measurable_coe b.norm_value_le (ball y (5 * r)) isOpen_ball
  have hyu : dist (y + u) y = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hyv : dist (y + r • v) y = ‖r • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hin : ∀ z : Plane, dist z y ≤ 3 / 2 * r + 3 / 4 →
      closedBall z (3 / 4 * r) ⊆ ball y (5 * r) := fun z hz => closedBall_subset_ball' (by linarith)
  refine abs_logMean_shift_le hr hp.continuousOn h0 (by linarith) (hin _ (by rw [hyu]; exact hun))
    (hin _ (by rw [hyv]; linarith)) fun x hx => ?_
  have hx1 := dist_le_of_mem_square hx
  rw [dist_zero_right] at hx1
  have hb : ball (x + (y + u)) (2 * 1) ⊆ ball y (5 * r) := by
    refine ball_subset_ball' ?_
    have : dist (x + (y + u)) y ≤ ‖x‖ + ‖u‖ := by
      rw [dist_eq_norm, show x + (y + u) - y = x + u by abel]
      exact norm_add_le _ _
    linarith
  have hw1 := hrule.2.1 _ hb isOpen_ball w hw
  have hm1 : x + (y + u) ∈ ball (x + (y + u)) 1 := mem_ball_self one_pos
  have hm2 : x + (y + r • v) ∈ ball (x + (y + u)) 1 := by
    rw [mem_ball, dist_comm, dist_eq_norm,
      show x + (y + u) - (x + (y + r • v)) = u - r • v by abel]
    linarith
  exact ⟨hsmall η 1 b _ hη.le one_pos (by linarith) w hw1 _ hm1 _ hm2,
    hsmall η 1 b _ hη.le one_pos (by linarith) w hw1 _ hm2 _ hm1⟩

end DensTiles

open DensTiles in
/-- `u.s910.typical.det`, §9.2. -/
theorem Density.TypicalBound.proof_of (hH : Good.Harnack.Stmt) (hAv : Good.Averages.Stmt)
    (hL : Density.LocalTerm.Stmt) : Density.TypicalBound.Stmt := by
  have hG := Good.RingDensity.proof
  have hSA := Density.SmallAverage.proof
  have hSH := Density.SmallHarnack.proof
  have hR := Density.SolutionRules.proof
  obtain ⟨δA, CA, hδA, hCA, hAv⟩ := hAv 8 le_rfl
  replace hAv : AveragesAt δA CA := hAv
  obtain ⟨δH, CH, hδH, hCH, hH⟩ := exists_harnack hG hH hSA
  replace hH : HarnackAt δH CH := hH
  obtain ⟨C₁', hC₁⟩ := hSH.1 1
  obtain ⟨C₁, hC₁1, hC₁'⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ C₁' ≤ C₁ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlC₁ := Real.log_nonneg hC₁1
  have hlCH := Real.log_nonneg hCH
  have hl2CH := Real.log_nonneg (by linarith : 1 ≤ 2 * CH)
  -- Harnack's inequality at lengths up to `1/η`
  have hsmall : SmallHarnackAt C₁ := by
    intro η r b y hη hr hηr w hw x hx x' hx'
    refine (hC₁ η r b y hη hr hηr b.measurable_coe b.norm_value_le w hw x hx x' hx').trans ?_
    have := hw.2 x' (ball_subset_ball (by linarith) hx')
    gcongr
  refine ⟨min 1 (min δA δH), Real.log C₁ + (4 * CA + 2 * Real.log (2 * CH)) +
      (4 * Real.log C₁ + (8 * Real.log CH + 2)),
    ⟨lt_min one_pos (lt_min hδA hδH), min_le_left _ _⟩, ?_⟩
  intro μ _ Q hμ η r δ y v u N b hη hη1 hN hNr hv hu huv hδ0 hδ hT
  have hδA' : min 1 (min δA δH) ≤ δA := (min_le_right _ _).trans (min_le_left _ _)
  have hδH' : min 1 (min δA δH) ≤ δH := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1 : min 1 (min δA δH) ≤ 1 := min_le_left _ _
  set δ₀ := min 1 (min δA δH)
  have hN300 : (300 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by omega
  have hr300 : 300 ≤ r := hN300.trans hNr
  have hr : 0 < r := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = r / N := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by rw [hh]; exact (one_le_div hN0).2 hNr
  have hh0 : 0 < h := by linarith
  have hhr : h * 300 ≤ r := by
    rw [hh, div_mul_eq_mul_div, div_le_iff₀ hN0]
    gcongr
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hδδ₀ : δ ≤ δ₀ := by nlinarith
  refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨w, hw, rfl⟩
  change |logMean r y w - logMean r (y + r • v) w| ≤ _
  obtain ⟨⟨p, hp⟩, h0⟩ := id hw
  have hrule := hR η b b.measurable_coe b.norm_value_le (ball y (5 * r)) isOpen_ball
  -- distances
  have hvn : ‖r • v‖ ≤ 3 / 2 * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    have := norm_le_of_abs hv
    gcongr
    linarith
  have huvn : ‖u - r • v‖ ≤ 3 / 4 := by
    refine (norm_le_of_abs (c := 1 / 2) fun i => ?_).trans (by norm_num)
    simpa using huv i
  have hun : ‖u‖ ≤ 3 / 2 * r + 3 / 4 := by
    have := norm_add_le (u - r • v) (r • v)
    rw [sub_add_cancel] at this
    linarith
  have hyu : dist (y + u) y = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hyv : dist (y + r • v) y = ‖r • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hin : ∀ z : Plane, dist z y ≤ 3 / 2 * r + 3 / 4 →
      closedBall z (3 / 4 * r) ⊆ ball y (5 * r) := fun z hz => closedBall_subset_ball' (by linarith)
  -- from `r v` to `u`
  have step1 : |logMean r (y + u) w - logMean r (y + r • v) w| ≤ Real.log C₁ :=
    abs_logMean_lattice_le hR hC₁1 hsmall hη hη1 hr300 hvn huvn hun hw
  -- the tiles
  set A : (Fin 2 → Fin N) → Plane := fun k => subCentre y r N k with hA
  have hAd : ∀ k, dist (A k) y ≤ 3 / 4 * r := fun k => dist_subCentre_le y hr k
  have hAu : ∀ k, dist (A k + u) y ≤ 9 / 4 * r + 3 / 4 := fun k => by
    have h1 := dist_triangle (A k + u) (A k) y
    have h2 : dist (A k + u) (A k) = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith [hAd k]
  have hcentre : ∀ k a, a = A k ∨ a = A k + u → dist a y ≤ 9 / 4 * r + 3 / 4 := by
    rintro k a (rfl | rfl)
    · linarith [hAd k]
    · exact hAu k
  -- the averages over circles
  have hq : ∀ k a, a = A k ∨ a = A k + u →
      |Real.log (ringMean h a w) - Real.log (w y / density η b r y)| ≤
        2 * CA + Real.log (2 * CH) := fun k a ha =>
    abs_log_centre_le hG hR hCA.le hCH hAv hH hN300 hr300 hh hh0 (hδδ₀.trans hδA') hδH' hδ0
      (hδ.trans hδ1) (fun i hi => by
        have h3 := hT.octaves k a ha i (by rw [← hh]; exact hi)
        rwa [← hh] at h3) hT.whole (hcentre k a ha) hw
  have hfirst : ∀ k, |Real.log (ringMean h (A k) w) - Real.log (ringMean h (A k + u) w)| ≤
      4 * CA + 2 * Real.log (2 * CH) := by
    intro k
    have h3 := abs_le.1 (hq k _ (Or.inl rfl))
    have h4 := abs_le.1 (hq k _ (Or.inr rfl))
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  -- the local terms
  have hball8 : ∀ k a, a = A k ∨ a = A k + u → ball a (8 * h) ⊆ ball y (5 * r) := fun k a ha =>
    ball_subset_ball' (by linarith [hcentre k a ha])
  have hcl8 : ∀ a : Plane, closedBall a h ⊆ ball a (8 * h) := fun a =>
    closedBall_subset_ball (by linarith)
  have hsecond : |((N : ℝ) ^ 2)⁻¹ * ∑ k, (logGap h (A k) w - logGap h (A k + u) w)| ≤
      4 * Real.log C₁ + (8 * Real.log CH + 2) := by
    rcases le_or_gt (η * h) 1 with hηh | hηh
    · have h1 : ∀ k a, a = A k ∨ a = A k + u → |logGap h a w| ≤ 2 * Real.log C₁ := by
        intro k a ha
        have h2 : closedBall a h ⊆ ball y (5 * r) := (hcl8 a).trans (hball8 k a ha)
        exact abs_logGap_le hG hL hh0 (by linarith) (hp.continuousOn.mono h2)
          (fun x hx => h0 x (h2 hx)) (hsmall η h b a hη.le hh0 hηh w (hrule.2.1 _
            ((ball_subset_ball (by linarith)).trans (hball8 k a ha)) isOpen_ball w hw))
      refine (abs_average_sum_le hNpos (C := 4 * Real.log C₁) fun k => ?_).trans (by linarith)
      have h2 := abs_le.1 (h1 k _ (Or.inl rfl))
      have h3 := abs_le.1 (h1 k _ (Or.inr rfl))
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · have h1 := abs_sum_logGap_le (b := b) (c := 4 * Real.log CH) hL hμ hNpos (A := A) (w := w)
        hη hh0 hu (fun k a ha => abs_logGap_sub_localTerm_le hL hR hCH hH hη hh0 hδH' (by
          have hgood := hT.tiles (by rw [← hh]; exact hηh) k a ha
          rwa [← hh] at hgood) (hrule.2.1 _ (hball8 k a ha) isOpen_ball w hw)) (fun x hx => by
          have h2 := hT.mean (by rw [← hh]; exact hηh) x hx
          rwa [← hh] at h2)
      linarith
  -- the sum of (9.15)
  have hi1 := integrableOn_log hp.continuousOn h0 (hin y (by rw [dist_self]; positivity))
  have hi2 := integrableOn_log hp.continuousOn h0 (hin (y + u) (by rw [hyu]; exact hun))
  have step2 : |logMean r y w - logMean r (y + u) w| ≤
      (4 * CA + 2 * Real.log (2 * CH)) + (4 * Real.log C₁ + (8 * Real.log CH + 2)) := by
    have e1 : ∀ a, logMean h a w = Real.log (ringMean h a w) - logGap h a w := fun a => by
      rw [logGap, ringMean, sub_sub_cancel]
    have e : logMean r y w - logMean r (y + u) w =
        ((N : ℝ) ^ 2)⁻¹ * ∑ k, (Real.log (ringMean h (A k) w) - Real.log (ringMean h (A k + u) w)) -
        ((N : ℝ) ^ 2)⁻¹ * ∑ k, (logGap h (A k) w - logGap h (A k + u) w) := by
      rw [logMean_eq_sum hr hNpos hi1, logMean_eq_sum hr hNpos hi2, ← hh, ← mul_sub, ← mul_sub,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [subCentre_add_right, e1, e1]
      ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (abs_average_sum_le hNpos hfirst) hsecond)
  calc _ ≤ _ := abs_sub_le _ (logMean r (y + u) w) _
    _ ≤ _ := add_le_add step2 step1
    _ = _ := by ring

end PlanarDrift
