module

public import PlanarDrift.Proofs.Bg.Prob.ColoredExp
public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Density.Neighbors.Octave
public import PlanarDrift.Proofs.Model.SetupIndep
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Targets `Density.RadialAnnulus.Stmt` and `Density.RadialCenter.Stmt`, Lemma 9.4,
§9.2: the sum over the octaves, with independence in five classes, and the classical Harnack
inequality at lengths of order one for the value at the centre. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

namespace NeighborChain

variable {η s : ℝ}

/-- The annulus of the octave `2^i s` lies in that of the lemma. -/
lemma annulus_octave_subset (hs : 0 < s) (y : Plane) {i m : ℕ} (hi : i < m) :
    annulus y (2 ^ i * s / 6) (5 / 2 * (2 ^ i * s)) ⊆ annulus y (s / 6) (5 / 4 * (2 ^ m * s)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hi
  rw [pow_succ] at h2
  intro x hx
  exact ⟨lt_of_le_of_lt (by nlinarith) hx.1, lt_of_lt_of_le hx.2 (by nlinarith)⟩

/-- The sum over the octaves, §9.2. -/
lemma abs_ringLogMean_le_sum (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) (hη : 0 ≤ η) (hs : 0 < s) (b : Drift) (y : Plane) (m : ℕ)
    {w : Plane → ℝ} (hw : w ∈ posSols η b (annulus y (s / 6) (5 / 4 * (2 ^ m * s)))) :
    |ringLogMean s y w - ringLogMean (2 ^ m * s) y w| ≤
      ∑ i ∈ Finset.range m, octaveSup η b (2 ^ i * s) y := by
  have key : ∀ n ≤ m, |ringLogMean s y w - ringLogMean (2 ^ n * s) y w| ≤
      ∑ i ∈ Finset.range n, octaveSup η b (2 ^ i * s) y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := abs_ringLogMean_sub_le hG hS hR hη (t := 2 ^ n * s) (by positivity) b y
        ((hR η b b.measurable_coe b.norm_value_le _ (isOpen_annulus _ _ _)).2.1 _
          (annulus_octave_subset hs y hn) (isOpen_annulus _ _ _) w hw)
      rw [show 2 * (2 ^ n * s) = 2 ^ (n + 1) * s by ring] at h1
      rw [Finset.sum_range_succ]
      exact (abs_sub_le _ _ _).trans (add_le_add (ih (by omega)) h1)
  exact key m le_rfl

/-- The annuli of every fifth octave have distance at least one, §9.2. -/
lemma one_le_dist_annuli (hs : 1 ≤ s) (y : Plane) {i j : ℕ} (hij : i + 5 ≤ j) {x x' : Plane}
    (hx : x ∈ annulus y (2 ^ i * s / 6) (5 / 2 * (2 ^ i * s)))
    (hx' : x' ∈ annulus y (2 ^ j * s / 6) (5 / 2 * (2 ^ j * s))) : 1 ≤ dist x x' := by
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (i + 5) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have h3 : (1 : ℝ) ≤ 2 ^ i * s := one_le_mul_of_one_le_of_one_le h1 hs
  have h4 : 32 * (2 ^ i * s) ≤ 2 ^ j * s := by rw [pow_add] at h2; nlinarith
  have h5 := dist_triangle x' x y
  rw [dist_comm x' x] at h5
  linarith [hx.2, hx'.1]

/-- The exponential moments of the sum over the octaves, §9.2. -/
lemma lintegral_exp_sum_octaveSup_le (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q C₀ α β : ℝ} (hQ : IsDriftLaw μ Q)
    (hη : 0 ≤ η) (hs : 1 ≤ s) (y : Plane) (m : ℕ) (hβ : 0 < β) (hβα : 85 * β ≤ α)
    (hN : NeighborBound μ η C₀ α (2 ^ m * s)) :
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β *
      ∑ i ∈ Finset.range m, octaveSup η b (2 ^ i * s) y)) ∂μ ≤
        ENNReal.ofReal (Real.exp (C₀ * 17 * β * m)) := by
  have hs0 : 0 < s := by linarith
  have ht : ∀ i : ℕ, 0 < 2 ^ i * s := fun i => by positivity
  have hm := fun i : ℕ => (measurable_octaveSup hG hS hη (ht i) y).const_mul β
  have h1 := Bg.ColoredExp.proof Drift ℕ (Fin 5) μ (Finset.range m) (fun i => Fin.ofNat 5 i)
    (fun i b => β * octaveSup η b (2 ^ i * s) y) (fun i => (hm i).aemeasurable) fun c => by
      refine (Drift.Independent.proof_of Bg.SeparatedIndep.proof μ Q hQ {i // Fin.ofNat 5 i = c}
        (fun i => annulus y (2 ^ (i : ℕ) * s / 6) (5 / 2 * (2 ^ (i : ℕ) * s)))
        (fun i => isOpen_annulus _ _ _) ?_).2 (fun _ => ℝ) _ (fun i => hm i) fun i b => ?_
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij x hx x' hx'
        have hne : i ≠ j := fun h => hij (Subtype.ext h)
        have hmod : i % 5 = j % 5 := by
          have := congrArg Fin.val (hi.trans hj.symm)
          simpa [Fin.ofNat] using this
        rcases lt_or_gt_of_ne hne with h | h
        · have h5 : i + 5 ≤ j := by omega
          exact one_le_dist_annuli hs y h5 hx hx'
        · have h5 : j + 5 ≤ i := by omega
          rw [dist_comm]
          exact one_le_dist_annuli hs y h5 hx' hx
      · exact congrArg (β * ·) (octaveSup_cut hG hS hη (ht i) y b)
  simp only [← Finset.mul_sum] at h1
  refine h1.trans ?_
  calc _ ≤ ∏ i ∈ Finset.range m, ENNReal.ofReal (Real.exp (C₀ * 17 * β)) := by
        refine Finset.prod_le_prod fun i hi => ?_
        have h2 : (2 : ℝ) ^ i ≤ 2 ^ m :=
          pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
        have h3 := lintegral_exp_octaveSup_le hG hS (β := 5 * β) hη (ht i)
          (T := 2 ^ m * s) (by nlinarith [ht i]) (by linarith) (by linarith) hN y
        have e : ENNReal.ofReal (Real.exp (C₀ * 17 * β)) =
            ENNReal.ofReal (Real.exp (C₀ * (17 * (5 * β)))) ^ (1 / 5 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2; ring
        rw [e]
        simp only [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc] at h3 ⊢
        exact ENNReal.rpow_le_rpow h3 (by norm_num)
    _ = _ := by
        rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← Real.exp_nat_mul]
        congr 2; ring

end NeighborChain

open NeighborChain

/-- Lemma 9.4 (i), §9.2. -/
theorem Density.RadialAnnulus.proof_of (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) : Density.RadialAnnulus.Stmt := by
  intro C₀
  refine ⟨C₀ * 17, 1 / 85, by norm_num, ?_⟩
  intro μ _ Q hQ η α s m y hη hα hs hN β hβ hβα
  refine le_trans (lintegral_mono fun b => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    (lintegral_exp_sum_octaveSup_le hG hS hQ hη hs y m (by linarith) (by linarith) hN)
  refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ ?_) (by linarith)
  · rintro _ ⟨w, hw, rfl⟩
    exact abs_ringLogMean_le_sum hG hS hR hη (by linarith) b y m hw
  · exact Finset.sum_nonneg fun i _ => octaveSup_nonneg hS hη (by positivity) b y

namespace NeighborChain

/-- The value at the centre and the average `M̄_s`, `1 ≤ s ≤ 2`, §9.2. -/
lemma abs_log_sub_ringLogMean_le (hG : Density.Ring.Stmt) (hR : Density.SolutionRules.Stmt)
    {η s d A : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (hd : 5 ≤ d) (b : Drift) (y : Plane) (hA : 1 ≤ A)
    (hH : ∀ w ∈ posSols η b (ball y (2 * (5 / 2))), ∀ x ∈ ball y (5 / 2), ∀ x' ∈ ball y (5 / 2),
      w x ≤ A * w x') {w : Plane → ℝ} (hw : w ∈ posSols η b (ball y d)) :
    |Real.log (w y) - ringLogMean s y w| ≤ Real.log A := by
  have := isProbabilityMeasure_ring hG
  have hr : 0 < s / 16 := by linarith
  obtain ⟨p, hp⟩ := hw.1
  have hw5 := (hR η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1
    (ball y (2 * (5 / 2))) (ball_subset_ball (by linarith)) isOpen_ball w hw
  have hlog : ∀ x ∈ ball y (5 / 2 : ℝ), |Real.log (w y) - Real.log (w x)| ≤ Real.log A := by
    intro x hx
    have hy : y ∈ ball y (5 / 2 : ℝ) := mem_ball_self (by norm_num)
    have hsub : ball y (5 / 2 : ℝ) ⊆ ball y d := ball_subset_ball (by linarith)
    have py := hw.2 y (hsub hy)
    have px := hw.2 x (hsub hx)
    have h1 := Real.log_le_log py (hH w hw5 y hy x hx)
    have h2 := Real.log_le_log px (hH w hw5 x hx y hy)
    rw [Real.log_mul (by linarith) px.ne'] at h1
    rw [Real.log_mul (by linarith) py.ne'] at h2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨f, B, hf, hB, hfw⟩ := exists_log hp.continuousOn hw.2
    (isCompact_closedBall y (17 / 16 * s)) (closedBall_subset_ball (by linarith))
  have hP : Measurable fun x : Plane => y + s • x := (measurable_const_smul s).const_add y
  have hi := integrable_average ringMeasure hf hB hr hP
  rw [ringLogMean_eq hG hs y hfw fun z _ hz => hz]
  have e : Real.log (w y) = ∫ _, Real.log (w y) ∂ringMeasure := by simp
  rw [e, ← integral_sub (integrable_const _) hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Real.log A) ?_).trans (by simp)
  filter_upwards [ae_ringMeasure hG] with x hx
  have hsq : ∀ z ∈ openSquare (y + s • x) (s / 16), z ∈ closedBall y (17 / 16 * s) := fun z hz =>
    (dist_mem_of_square hs hx hz).2
  rw [← hfw _ _ hsq, logMean]
  -- the average of `log w(y) - log w` over a square
  have hv : volume.real (openSquare (y + s • x) (s / 16)) = (s / 16) ^ 2 :=
    Hoelder.volume_real_openSquare _ hr.le
  have hvt : volume (openSquare (y + s • x) (s / 16)) < ∞ := by
    rw [Triadic.volume_openSquare]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun z => Real.log (w z)) (openSquare (y + s • x) (s / 16)) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall y (17 / 16 * s)) ?_ |>.mono_set
      hsq
    exact (hp.continuousOn.mono (closedBall_subset_ball (by linarith))).log fun z hz =>
      (hw.2 z (closedBall_subset_ball (by linarith) hz)).ne'
  have hcst : IntegrableOn (fun _ => Real.log (w y)) (openSquare (y + s • x) (s / 16)) :=
    integrableOn_const hvt.ne
  have h3 := norm_setIntegral_le_of_norm_le_const (C := Real.log A)
    (f := fun z => Real.log (w y) - Real.log (w z)) hvt fun z hz =>
      hlog z (closedBall_subset_ball (by linarith) (hsq z hz))
  rw [integral_sub hcst hint, setIntegral_const, hv, smul_eq_mul] at h3
  have h4 : Real.log (w y) - ⨍ z in openSquare (y + s • x) (s / 16), Real.log (w z) =
      ((s / 16) ^ 2)⁻¹ * ((s / 16) ^ 2 * Real.log (w y) -
        ∫ z in openSquare (y + s • x) (s / 16), Real.log (w z)) := by
    rw [setAverage_eq, hv, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ (by positivity)]
  rw [h4, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ (s / 16) ^ 2),
    inv_mul_le_iff₀ (by positivity)]
  linarith

end NeighborChain

/-- Lemma 9.4 (ii), §9.2. -/
theorem Density.RadialCenter.proof_of (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) (hH : Density.SmallHarnack.Stmt) :
    Density.RadialCenter.Stmt := by
  intro C₀
  obtain ⟨A₀, hA₀⟩ := hH.1 (5 / 2)
  obtain ⟨A, hA1, hAA⟩ : ∃ A : ℝ, 1 ≤ A ∧ A₀ ≤ A := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨Real.log A + |C₀ * 17|, 1 / 85, by norm_num, ?_⟩
  intro μ _ Q hQ η α s d m y hη hη1 hα hs hs2 hd hdt hN β hβ hβα
  have hs0 : 0 < s := by linarith
  have hsub : annulus y (s / 6) (5 / 4 * (2 ^ m * s)) ⊆ ball y d := fun x hx =>
    lt_of_lt_of_le hx.2 hdt
  calc _ ≤ ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * Real.log A)) * ENNReal.ofReal (Real.exp
        (β * ∑ i ∈ Finset.range m, octaveSup η b (2 ^ i * s) y)) ∂μ := by
        refine lintegral_mono fun b => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
        have h0 : 0 ≤ ∑ i ∈ Finset.range m, octaveSup η b (2 ^ i * s) y :=
          Finset.sum_nonneg fun i _ => octaveSup_nonneg hS hη (by positivity) b y
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (by linarith)) (by linarith)))
        rintro _ ⟨w, hw, rfl⟩
        refine (abs_sub_le _ (ringLogMean s y w) _).trans (add_le_add ?_ ?_)
        · refine abs_log_sub_ringLogMean_le hG hR hs0 hs2 hd b y hA1 (fun w hw x hx x' hx' => ?_)
            hw
          have h1 := hA₀ η (5 / 2) b y hη (by norm_num) (by linarith) b.measurable_coe
            b.norm_value_le w hw x hx x' hx'
          have h2 : 0 < w x' := hw.2 x' (ball_subset_ball (by norm_num) hx')
          exact h1.trans (by gcongr)
        · exact abs_ringLogMean_le_sum hG hS hR hη hs0 b y m
            ((hR η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _ hsub
              (isOpen_annulus _ _ _) w hw)
    _ ≤ ENNReal.ofReal (Real.exp (β * Real.log A)) *
          ENNReal.ofReal (Real.exp (C₀ * 17 * β * m)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_exp_sum_octaveSup_le hG hS hQ hη hs y m (by linarith) (by linarith) hN
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have h1 : C₀ * 17 * (β * m) ≤ |C₀ * 17| * (β * m) := by
          gcongr; exact le_abs_self _
        have h2 : 0 ≤ Real.log A * (β * m) := by positivity
        have h3 : 0 ≤ |C₀ * 17| * β := by positivity
        linarith

end PlanarDrift
