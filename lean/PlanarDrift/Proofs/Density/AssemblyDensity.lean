module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Bg.ProbExp
public import PlanarDrift.Statements.Density.Main
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Shell
public import PlanarDrift.Statements.Density.Suprema

/-! Assembly of Proposition 4.8 (§9.3) from (9.22), Proposition 9.3, the classical Harnack
inequality at lengths up to `1/η`, and Hölder's inequality. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

/-- The integral of the exponential of a real variable. -/
noncomputable def expMoment (μ : Measure Drift) (X : Drift → ℝ) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (Real.exp (X b)) ∂μ

/-- Hölder's inequality with three factors. -/
lemma expMoment_add_three_le (hE : Bg.ExpHolder.Stmt) {μ : Measure Drift} [IsProbabilityMeasure μ]
    {X Y Z : Drift → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {G : ℝ≥0∞}
    (h₁ : expMoment μ (fun b => 3 * X b) ≤ G) (h₂ : expMoment μ (fun b => 3 * Y b) ≤ G)
    (h₃ : expMoment μ (fun b => 3 * Z b) ≤ G) :
    expMoment μ (fun b => X b + Y b + Z b) ≤ G := by
  have h := hE Drift (Fin 3) μ Finset.univ ![X, Y, Z] (fun _ => 1 / 3)
    (fun i _ => by fin_cases i <;> [exact hX.aemeasurable; exact hY.aemeasurable;
      exact hZ.aemeasurable]) (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_three])
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have e : ∀ t : ℝ, t / (1 / 3) = 3 * t := fun t => by ring
  simp only [e] at h
  refine h.trans ?_
  calc _ ≤ G ^ (1 / 3 : ℝ) * G ^ (1 / 3 : ℝ) * G ^ (1 / 3 : ℝ) := by
        gcongr <;> assumption
    _ = G := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num

/-- The nearest lattice point. -/
lemma exists_latticePoint (x : Plane) : ∃ z : Fin 2 → ℤ, dist x (latticePoint z) < 1 := by
  refine ⟨fun i => round (x i), ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
  have h : ∀ i, dist (x i) (latticePoint (fun i => round (x i)) i) ^ 2 ≤ (1 / 2) ^ 2 := fun i => by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round (x i)) 2
  have h0 := h 0
  have h1 := h 1
  linarith

/-- A power of two in `(r/4, r/2]`, for `r ≥ 2`. -/
lemma exists_two_pow {r : ℝ} (hr : 2 ≤ r) : ∃ k : ℕ, r / 4 < 2 ^ k ∧ (2 : ℝ) ^ k ≤ r / 2 := by
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (x := r / 2) (y := (2 : ℝ)) (by linarith) (by norm_num)
  exact ⟨k, by rw [pow_succ] at h2; linarith, h1⟩

/-- The larger one of the two suprema in (9.22). -/
noncomputable def centreSup (η : ℝ) (b : Plane → Plane) (r s : ℝ) (z : Plane) : ℝ :=
  max (sSup ((fun w => 1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)))
    (sSup ((fun w => -1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)))

/-- The annulus in `Density.RingSup.Stmt` lies in the disk. -/
lemma ring_subset {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 2) (z : Plane) :
    {x | 2 / 5 * s ≤ dist x z ∧ dist x z ≤ 11 / 10 * s} ⊆ ball z r := fun x hx => by
  rw [mem_ball]; linarith [hx.2]

lemma le_centreSup (hS : Density.RingSup.Stmt) {η r s : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ r / 2) (z : Plane) (b : Drift) {w : Plane → ℝ} (hw : w ∈ posSols η b (ball z r)) :
    |Real.log (w z) - ringLogMean s z w| ≤ centreSup η b r s z := by
  have h : ∀ σ : ℝ, σ * (Real.log (w z) - ringLogMean s z w) ≤
      sSup ((fun w => σ * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)) :=
    fun σ => le_csSup (((hS η z (ball z r) (fun t => σ * t) hη isOpen_ball
      ((convex_ball z r).isConnected ⟨z, mem_ball_self hr⟩) isBounded_ball (by fun_prop) (posSols η)
      (Or.inl rfl) s hs (ring_subset hr hsr z)).2 (mem_ball_self hr)).1 b) ⟨w, hw, rfl⟩
  rw [abs_le', centreSup]
  constructor
  · exact le_max_of_le_left (by simpa using h 1)
  · exact le_max_of_le_right (by simpa using h (-1))

lemma measurable_centreSup (hS : Density.RingSup.Stmt) {η r s : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (hs : 0 < s) (hsr : s ≤ r / 2) (z : Plane) :
    Measurable fun b : Drift => centreSup η b r s z := by
  have h : ∀ σ : ℝ, Measurable fun b : Drift =>
      sSup ((fun w => σ * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)) :=
    fun σ => (((hS η z (ball z r) (fun t => σ * t) hη isOpen_ball
      ((convex_ball z r).isConnected ⟨z, mem_ball_self hr⟩) isBounded_ball (by fun_prop) (posSols η)
      (Or.inl rfl) s hs (ring_subset hr hsr z)).2 (mem_ball_self hr)).2).mono
        (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  exact (h 1).max (h (-1))

/-- The exponential moment of the larger supremum. -/
lemma expMoment_centreSup_le {μ : Measure Drift} {η r s q : ℝ} {z : Plane} {G : ℝ≥0∞} (hq : 0 ≤ q)
    (h : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (q *
      sSup ((fun w => σ * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)))) ∂μ ≤ G)
    (hm : Measurable fun b : Drift =>
      sSup ((fun w => 1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r))) :
    expMoment μ (fun b => q * centreSup η b r s z) ≤ 2 * G := by
  calc _ ≤ ∫⁻ b : Drift, (ENNReal.ofReal (Real.exp (q * sSup ((fun w =>
          1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)))) +
        ENNReal.ofReal (Real.exp (q * sSup ((fun w =>
          -1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r))))) ∂μ := by
        refine lintegral_mono fun b => ?_
        change ENNReal.ofReal (Real.exp (q * centreSup η b r s z)) ≤ _
        rw [centreSup, mul_max_of_nonneg _ _ hq]
        rcases max_choice (q * sSup ((fun w =>
          1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r)))
          (q * sSup ((fun w =>
          -1 * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r))) with h | h
        · rw [h]; exact le_self_add
        · rw [h]; exact le_add_self
    _ ≤ G + G := by
        rw [lintegral_add_left ((hm.const_mul q).exp.ennreal_ofReal)]
        exact add_le_add (h 1 (Or.inl rfl)) (h (-1) (Or.inr rfl))
    _ = 2 * G := (two_mul G).symm

/-- The comparison of two values through the averages, §9.3. -/
lemma harnackRatio_le (hR : Density.SolutionRules.Stmt) (hS : Density.RingSup.Stmt) {η r s A : ℝ}
    {b : Drift} {x y x' y' : Plane} {L : ℝ} (hη : 0 ≤ η) (hr : 4 ≤ r) (hs : 0 < s)
    (hsr : s ≤ r / 2) (hxy : dist x y ≤ r) (hx : dist x x' < 1) (hy : dist y y' < 1) (hA : 0 < A)
    (hH : ∀ c, ∀ w ∈ posSols η b (ball c (2 * 1)), ∀ u ∈ ball c 1, ∀ u' ∈ ball c 1,
      w u ≤ A * w u')
    (hL : ∀ w ∈ posSols η b (ball x (3 * r)), |ringLogMean s x' w - ringLogMean s y' w| ≤ L) :
    harnackRatio η b r x y ≤ Real.exp (2 * Real.log A +
      (centreSup η b r s x' + centreSup η b r s y' + L)) := by
  refine Real.sSup_le ?_ (Real.exp_pos _).le
  rintro _ ⟨w, hw, rfl⟩
  have hsub : ∀ c t, dist c x + t ≤ 3 * r → ball c t ⊆ ball x (3 * r) := fun c t h =>
    ball_subset_ball' (by linarith)
  have hres : ∀ c t, dist c x + t ≤ 3 * r → w ∈ posSols η b (ball c t) := fun c t h =>
    (hR η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _ (hsub c t h) isOpen_ball w hw
  have hx' : dist x' x < 1 := by rwa [dist_comm]
  have hy' : dist y' x < r + 1 := by
    have := dist_triangle y' y x
    rw [dist_comm y' y, dist_comm y x] at this
    linarith
  have hpos : ∀ u ∈ ball x (3 * r), 0 < w u := hw.2
  have hw1 : ∀ c u, dist c x + 2 ≤ 3 * r → dist c u < 1 → |Real.log (w c) - Real.log (w u)| ≤
      Real.log A := fun c u hc hu => by
    have hm := hres c (2 * 1) (by linarith)
    have hc0 : 0 < w c := hpos c (hsub c 2 hc (mem_ball_self two_pos))
    have hu0 : 0 < w u := hpos u (hsub c 2 hc (by rw [mem_ball, dist_comm]; linarith))
    have hcm : c ∈ ball c (1 : ℝ) := mem_ball_self one_pos
    have hum : u ∈ ball c (1 : ℝ) := by rwa [mem_ball, dist_comm]
    have h1 := Real.log_le_log hc0 (hH c w hm c hcm u hum)
    have h2 := Real.log_le_log hu0 (hH c w hm u hum c hcm)
    rw [Real.log_mul hA.ne' hu0.ne'] at h1
    rw [Real.log_mul hA.ne' hc0.ne'] at h2
    rw [abs_le]; constructor <;> linarith
  have t₁ := hw1 x x' (by rw [dist_self]; linarith) hx
  have t₂ := le_centreSup hS hη (by linarith) hs hsr x' b (hres x' r (by linarith))
  have t₃ := hL w hw
  have t₄ := le_centreSup hS hη (by linarith) hs hsr y' b (hres y' r (by linarith))
  have t₅ := hw1 y y' (by rw [dist_comm]; linarith) hy
  have hx0 : 0 < w x := hpos x (mem_ball_self (by linarith))
  have hy0 : 0 < w y := hpos y (by rw [mem_ball, dist_comm]; linarith)
  have key : |Real.log (w x) - Real.log (w y)| ≤ 2 * Real.log A +
      (centreSup η b r s x' + centreSup η b r s y' + L) := by
    rw [abs_le] at *
    constructor <;> linarith [t₁.1, t₁.2, t₂.1, t₂.2, t₃.1, t₃.2, t₄.1, t₄.2, t₅.1, t₅.2]
  rw [abs_le'] at key
  refine max_le ?_ ?_
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div hx0.ne' hy0.ne']; exact key.1
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div hy0.ne' hx0.ne']
    linarith [key.2]

/-! ### The constants -/

/-- `e^{ap} ≤ g^{-ap²}` for `g ≤ e⁻¹`, `p ≥ 1`. -/
lemma exp_le_rpow {g a p : ℝ} (hg : 0 < g) (hg1 : g ≤ Real.exp (-1)) (ha : 0 ≤ a) (hp : 1 ≤ p) :
    Real.exp (a * p) ≤ g ^ (-(a * p ^ 2)) := by
  rw [Real.rpow_def_of_pos hg, Real.exp_le_exp]
  have h1 : Real.log g ≤ -1 := by simpa using Real.log_le_log hg hg1
  have h2 : a * p ≤ a * p ^ 2 := by gcongr; nlinarith
  nlinarith [mul_nonneg ha (sq_nonneg p)]

/-- The constants at the end of the proof. -/
lemma density_const_le {g p a c d : ℝ} (hg : 0 < g) (hg1 : g ≤ Real.exp (-1)) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.exp (a * p) * (2 * (c * g ^ (-(9 * c * p ^ 2))) + Real.exp (d * p)) ≤
      (2 * c + 1 + (a + 9 * c + d)) * g ^ (-((2 * c + 1 + (a + 9 * c + d)) * p ^ 2)) := by
  have hg2 : g ≤ 1 := hg1.trans (Real.exp_le_one_iff.2 (by norm_num))
  have mono : ∀ {u v : ℝ}, u ≤ v → g ^ (-(u * p ^ 2)) ≤ g ^ (-(v * p ^ 2)) := fun h =>
    Real.rpow_le_rpow_of_exponent_ge hg hg2 (by nlinarith [sq_nonneg p])
  have e₁ := exp_le_rpow hg hg1 ha hp
  have e₂ := exp_le_rpow hg hg1 hd hp
  have m₁ : g ^ (-(9 * c * p ^ 2)) ≤ g ^ (-((9 * c + d) * p ^ 2)) := mono (by linarith)
  have m₂ : g ^ (-(d * p ^ 2)) ≤ g ^ (-((9 * c + d) * p ^ 2)) := mono (by linarith)
  calc _ ≤ g ^ (-(a * p ^ 2)) * (2 * (c * g ^ (-((9 * c + d) * p ^ 2))) +
        g ^ (-((9 * c + d) * p ^ 2))) := by
        gcongr
        exact e₂.trans m₂
    _ = (2 * c + 1) * (g ^ (-(a * p ^ 2)) * g ^ (-((9 * c + d) * p ^ 2))) := by ring
    _ = (2 * c + 1) * g ^ (-((a + 9 * c + d) * p ^ 2)) := by
        rw [← Real.rpow_add hg]; congr 2; ring
    _ ≤ _ := mul_le_mul (by linarith) (mono (by linarith)) (by positivity) (by positivity)

/-- The bound of (9.22) with a larger constant. -/
lemma centre_const_mono {g q C C' : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (h : C ≤ C') (hC' : 0 ≤ C') :
    ENNReal.ofReal (C * g ^ (-(C * q ^ 2))) ≤ ENNReal.ofReal (C' * g ^ (-(C' * q ^ 2))) := by
  exact ENNReal.ofReal_le_ofReal (mul_le_mul h (Real.rpow_le_rpow_of_exponent_ge hg hg1
    (by nlinarith [sq_nonneg q])) (by positivity) hC')

/-! ### The moment for one length -/

/-- The moment for `r ≥ 4`, from the three moments of order `3p`, §9.3. -/
lemma lintegral_harnackRatio_le (hE : Bg.ExpHolder.Stmt) (hR : Density.SolutionRules.Stmt)
    (hS : Density.RingSup.Stmt) (hF : Density.HarnackRatio.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {η r s A p : ℝ} {x y x' y' : Plane} {L : Drift → ℝ} {G : ℝ≥0∞}
    (hη : 0 ≤ η) (hr : 4 ≤ r) (hs : 0 < s) (hsr : s ≤ r / 2) (hxy : dist x y ≤ r)
    (hx : dist x x' < 1) (hy : dist y y' < 1) (hA : 0 < A) (hp : 0 ≤ p) (hLm : Measurable L)
    (hH : ∀ b : Drift, ∀ c, ∀ w ∈ posSols η b (ball c (2 * 1)), ∀ u ∈ ball c 1, ∀ u' ∈ ball c 1,
      w u ≤ A * w u')
    (hL : ∀ b : Drift, ∀ w ∈ posSols η b (ball x (3 * r)),
      |ringLogMean s x' w - ringLogMean s y' w| ≤ L b)
    (h₁ : expMoment μ (fun b => 3 * p * centreSup η b r s x') ≤ G)
    (h₂ : expMoment μ (fun b => 3 * p * centreSup η b r s y') ≤ G)
    (h₃ : expMoment μ (fun b => 3 * p * L b) ≤ G) :
    ∫⁻ b : Drift, ENNReal.ofReal (harnackRatio η b r x y ^ p) ∂μ ≤
      ENNReal.ofReal (Real.exp (2 * Real.log A * p)) * G := by
  have m := fun z => (measurable_centreSup hS hη (by linarith) hs hsr z).const_mul p
  calc _ ≤ ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (2 * Real.log A * p)) * ENNReal.ofReal
        (Real.exp (p * centreSup η b r s x' + p * centreSup η b r s y' + p * L b)) ∂μ := by
        refine lintegral_mono fun b => ?_
        have h0 := (hF.1 η r b x y hη (by linarith) b.measurable_coe b.norm_value_le hxy).1
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.rpow_le_rpow (by linarith) (harnackRatio_le hR hS hη hr hs hsr hxy hx hy hA
          (hH b) (hL b)) hp).trans (le_of_eq ?_)
        rw [← Real.exp_mul]; congr 1; ring
    _ = ENNReal.ofReal (Real.exp (2 * Real.log A * p)) * expMoment μ
        (fun b => p * centreSup η b r s x' + p * centreSup η b r s y' + p * L b) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        refine expMoment_add_three_le hE (m x') (m y') (hLm.const_mul p) ?_ ?_ ?_
        · simpa only [mul_assoc] using h₁
        · simpa only [mul_assoc] using h₂
        · simpa only [mul_assoc] using h₃

/-- Proposition 4.8, §9.3. -/
theorem Density.Oscillation.proof_of (hC : Density.Center.Stmt) (hN : Density.Neighbors.Stmt)
    (hL : Density.RingShift.Stmt) (hS : Density.RingSup.Stmt) (hV : Density.SolutionRules.Stmt)
    (hH : Density.SmallHarnack.Stmt) (hF : Density.HarnackRatio.Stmt) (hE : Bg.ExpHolder.Stmt) :
    Density.Oscillation.Stmt := by
  intro μ _ Q hQ
  obtain ⟨C₁, h₁⟩ := hC μ Q hQ
  obtain ⟨C₀, P₂, hC₀, h₂⟩ := hN μ Q hQ
  obtain ⟨C₂, c, hc, h₃⟩ := hL C₀
  obtain ⟨A₀, hA₀⟩ := hH.1 1
  obtain ⟨C₃, hC₃⟩ := hF.2.1 1
  obtain ⟨A, hA1, hAA⟩ : ∃ A : ℝ, 1 ≤ A ∧ A₀ ≤ A := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D, hD1, hDD⟩ : ∃ D : ℝ, 1 ≤ D ∧ C₃ ≤ D := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c₁, hc₁, hcc⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ C₁ ≤ c₁ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨d, hd, hdd⟩ : ∃ d : ℝ, 0 ≤ d ∧ C₂ * 3 ≤ d := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD1
  refine ⟨2 * c₁ + 1 + (2 * Real.log A + Real.log D + 9 * c₁ + d), fun p₀ hp₀ => ?_⟩
  obtain ⟨P₁, h₁⟩ := h₁ (3 * p₀) (by linarith)
  obtain ⟨α, hα1, hα⟩ : ∃ α : ℝ, 1 ≤ α ∧ 3 * p₀ ≤ c * α :=
    ⟨max 1 (3 * p₀ / c), le_max_left _ _, by
      rw [← div_le_iff₀' hc]; exact le_max_right _ _⟩
  have hs := (UnderInduction.of_eventually (μ := μ) (P₀ := 0) hQ.nondegenerate
    (eventually_le (Real.exp_pos (-1)))).and
    (UnderInduction.of_small (μ := μ) (Q := Q) (P₀ := 0) (e := 1 / 4) (by norm_num))
  refine ⟨_, ((h₁.and (h₂ α hα1)).and hs).mono le_rfl ?_⟩
  rintro Cst P η R - hη hR ⟨⟨k₁, k₂⟩, k₃, k₄⟩ p hp r hr0 hr x y hxy
  obtain ⟨hg0, hg1⟩ := k₃ r
  have hg2 : coupling η Q r ≤ 1 := hg1.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hp1 : 1 ≤ p := hp.1
  rcases le_or_gt r η⁻¹ with hrη | hrη
  · -- the classical inequality
    have hηr : η * r ≤ 1 := by
      calc η * r ≤ η * η⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hη.ne'
    calc _ ≤ ∫⁻ _ : Drift, ENNReal.ofReal (Real.exp (Real.log D * p)) ∂μ := by
          refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal ?_
          have h0 := (hF.1 η r b x y hη.le hr0 b.measurable_coe b.norm_value_le hxy).1
          have h1 := (hC₃ η r b x y hη.le hr0 hηr b.measurable_coe b.norm_value_le hxy).trans hDD
          rw [Real.exp_mul, Real.exp_log (by linarith)]
          exact Real.rpow_le_rpow (by linarith) h1 (by linarith)
      _ = ENNReal.ofReal (Real.exp (Real.log D * p)) := by simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := density_const_le hg0 hg1 hp1 (a := 2 * Real.log A + Real.log D)
            (by linarith) hc₁ hd
          refine le_trans ?_ h2
          have h3 : 1 ≤ Real.exp (d * p) := Real.one_le_exp (by positivity)
          have h4 : 0 ≤ 2 * (c₁ * coupling η Q r ^ (-(9 * c₁ * p ^ 2))) := by positivity
          calc Real.exp (Real.log D * p) ≤ Real.exp ((2 * Real.log A + Real.log D) * p) * 1 := by
                rw [mul_one, Real.exp_le_exp]; gcongr; linarith
            _ ≤ _ := by gcongr; linarith
  · have hrR : r ≤ coupling η Q R ^ 5 * R := (le_max_iff.1 hr).resolve_left hrη.not_ge
    have hr4 : 4 ≤ r := by
      have : (4 : ℝ) ≤ η⁻¹ := by
        rw [show (4 : ℝ) = (1 / 4)⁻¹ by norm_num]; exact inv_anti₀ hη k₄
      linarith
    have hrR' : r ≤ R := by
      obtain ⟨hgR0, hgR1⟩ := k₃ R
      have : coupling η Q R ^ 5 ≤ 1 :=
        pow_le_one₀ hgR0.le (hgR1.trans (Real.exp_le_one_iff.2 (by norm_num)))
      nlinarith
    obtain ⟨k, hk1, hk2⟩ := exists_two_pow (r := r) (by linarith)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 ^ k := ⟨_, rfl⟩
    rw [← hs] at hk1 hk2
    have hs0 : 0 < s := by linarith
    obtain ⟨x', hx'⟩ := exists_latticePoint x
    obtain ⟨y', hy'⟩ := exists_latticePoint y
    have hdist : dist (latticePoint x') (latticePoint y') ≤ r + 2 := by
      have a₁ := dist_triangle4 (latticePoint x') x y (latticePoint y')
      rw [dist_comm (latticePoint x') x] at a₁
      linarith
    have hsN : NeighborBound μ η C₀ α s := fun r' h0 h1 => k₂ r' h0 (by linarith)
    obtain ⟨L, hLm, hLb, hLe⟩ := h₃ μ η α s hη.le hα1 hs0 hsN (latticePoint x') (latticePoint y')
      (by linarith)
    have hq : 3 * p ∈ Icc 1 (3 * p₀) := ⟨by linarith, by linarith [hp.2]⟩
    have hT := fun z => expMoment_centreSup_le (μ := μ) (η := η) (r := r) (s := s) (q := 3 * p)
      (z := latticePoint z) (by linarith)
      (fun σ hσ => (k₁ (3 * p) hq r s k z σ hrη hrR hs hk1 hk2 hσ).trans
        (centre_const_mono hg0 hg2 hcc hc₁))
      (((hS η (latticePoint z) (ball (latticePoint z) r) (fun t => 1 * t) hη.le isOpen_ball
        ((convex_ball _ r).isConnected ⟨_, mem_ball_self hr0⟩) isBounded_ball (by fun_prop)
        (posSols η) (Or.inl rfl) s hs0 (ring_subset hr0 hk2 _)).2 (mem_ball_self hr0)).2.mono
          (Drift.sigma_le isOpen_ball.measurableSet) le_rfl)
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (c₁ * coupling η Q r ^ (-(9 * c₁ * p ^ 2))) +
      Real.exp (d * p) := ⟨_, rfl⟩
    have hT' : ∀ z, expMoment μ (fun b => 3 * p * centreSup η b r s (latticePoint z)) ≤
        ENNReal.ofReal G := fun z => by
      refine (hT z).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), hG]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show c₁ * (3 * p) ^ 2 = 9 * c₁ * p ^ 2 by ring]
      linarith [Real.exp_pos (d * p)]
    have hL' : expMoment μ (fun b => 3 * p * L b) ≤ ENNReal.ofReal G := by
      refine (hLe (3 * p) hq.1 (hq.2.trans hα)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h5 : 0 ≤ 2 * (c₁ * coupling η Q r ^ (-(9 * c₁ * p ^ 2))) := by positivity
      have h6 : Real.exp (C₂ * (3 * p)) ≤ Real.exp (d * p) := by
        rw [← mul_assoc]; gcongr
      rw [hG]; linarith
    have hballs : ball (latticePoint x') (2 * s) ⊆ ball x (3 * r) ∧
        ball (latticePoint y') (2 * s) ⊆ ball x (3 * r) := by
      constructor <;> refine ball_subset_ball' ?_
      · rw [dist_comm]; linarith
      · have := dist_triangle (latticePoint y') y x
        rw [dist_comm (latticePoint y') y, dist_comm y x] at this
        linarith
    refine (lintegral_harnackRatio_le hE hV hS hF hη.le hr4 hs0 hk2 hxy hx' hy' (A := A)
      (by linarith) (by linarith) hLm (fun b e w hw u hu u' hu' => ?_)
      (fun b w hw => hLb b _ isOpen_ball (convex_ball _ _) hballs.1 hballs.2 w hw)
      (hT' x') (hT' y') hL').trans ?_
    · have h7 := hA₀ η 1 b e hη.le one_pos (by linarith) b.measurable_coe b.norm_value_le w hw
        u hu u' hu'
      have h8 : 0 < w u' := hw.2 u' (ball_subset_ball (by norm_num) hu')
      exact h7.trans (by gcongr)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (density_const_le hg0 hg1 hp1 (a := 2 * Real.log A + Real.log D)
        (by linarith) hc₁ hd)
      rw [hG]
      gcongr
      linarith

end PlanarDrift
