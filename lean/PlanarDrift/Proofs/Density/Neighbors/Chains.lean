module

public import PlanarDrift.Proofs.Bg.Prob.ExpHolder
public import PlanarDrift.Proofs.Bg.Prob.ExpJensen
public import PlanarDrift.Proofs.Density.AssemblyNeighbors

/-! Averages of chains of the variables `D_r`, for Lemma 9.4 and its addition (§9.2): the
average over `q`, for a probability measure `ν`, of `∑_{i<n} D_r(P(q) + i r v(q), v(q))`. It
bounds the difference of two averages of `M_r(·; w)`, its exponential moments are those of `D_r`,
and it is determined by the drift near the points of the chains. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.NeighborChain

variable {Y : Type} [MeasurableSpace Y]

/-- A variable which is measurable for the information of the drift in `U` does not distinguish two
drifts which are equal in `U`. -/
lemma eq_of_cut_eq {U : Set Plane} {F : Drift → ℝ} (hF : Measurable[Drift.sigma U] F)
    {b c : Drift} (h : Drift.cut U b = Drift.cut U c) : F b = F c := by
  obtain ⟨s, -, hs⟩ := hF (measurableSet_singleton (F c))
  have h1 : c ∈ Drift.cut U ⁻¹' s := by rw [hs]; rfl
  have h2 : b ∈ Drift.cut U ⁻¹' s := by rw [mem_preimage, h]; exact h1
  rw [hs] at h2
  exact h2

/-- `D_r` with a variable centre, displacement and drift. -/
lemma measurable_neighborSup (hS : Density.NeighborSup.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    {T : Type*} [MeasurableSpace T] {f u : T → Plane} {g : T → Drift} (hf : Measurable f)
    (hg : Measurable g) (hu : Measurable u) (hu1 : ∀ z i, |u z i| ≤ 1) :
    Measurable fun z => neighborSup η (g z) r (f z) (u z) := by
  have h1 : Measurable fun z => (⟨u z, hu1 z⟩ : {v : Plane // ∀ i, |v i| ≤ 1}) := hu.subtype_mk
  have h2 : Measurable fun z =>
      (((⟨u z, hu1 z⟩ : {v : Plane // ∀ i, |v i| ≤ 1}), f z), g z) := (h1.prodMk hf).prodMk hg
  have h3 := (hS.2.2.2 η r hη hr).2.comp h2
  simp only [Function.comp_def] at h3
  exact h3

/-- The average over `q` of the sum of `D_r` along the chain with `n` steps `r v(q)` from `P(q)`. -/
noncomputable def chainAvg (η : ℝ) (b : Plane → Plane) (r : ℝ) (n : ℕ) (ν : Measure Y)
    (P v : Y → Plane) : ℝ :=
  ∫ q, ∑ i ∈ Finset.range n, neighborSup η b r (P q + (i * r) • v q) (v q) ∂ν

section

variable {η r : ℝ} {n : ℕ} {ν : Measure Y} {P v : Y → Plane}

omit [MeasurableSpace Y] in
lemma sum_nonneg (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hv1 : ∀ q i, |v q i| ≤ 1) (b : Drift) (q : Y) :
    0 ≤ ∑ i ∈ Finset.range n, neighborSup η b r (P q + (i * r) • v q) (v q) :=
  Finset.sum_nonneg fun _ _ => (hS.1 η r b _ _ hη hr b.measurable_coe b.norm_value_le (hv1 q)).1

/-- The integrand is measurable jointly in a translation, the drift and `q`. -/
lemma measurable_sum (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (hP : Measurable P)
    (hv : Measurable v) (hv1 : ∀ q i, |v q i| ≤ 1) :
    Measurable fun z : (Plane × Drift) × Y => ∑ i ∈ Finset.range n,
      neighborSup η z.1.2 r (z.1.1 + P z.2 + (i * r) • v z.2) (v z.2) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h0 : Measurable fun z : (Plane × Drift) × Y => ((i : ℝ) * r) • v z.2 :=
    (hv.comp measurable_snd).const_smul ((i : ℝ) * r)
  have h2 : Measurable fun z : (Plane × Drift) × Y => z.1.1 + P z.2 + ((i : ℝ) * r) • v z.2 :=
    ((measurable_fst.comp measurable_fst).add (hP.comp measurable_snd)).add h0
  exact measurable_neighborSup hS hη hr h2 (measurable_snd.comp measurable_fst)
    (hv.comp measurable_snd) fun z => hv1 z.2

lemma measurable_sum_zero (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hP : Measurable P) (hv : Measurable v) (hv1 : ∀ q i, |v q i| ≤ 1) :
    Measurable fun z : Drift × Y => ∑ i ∈ Finset.range n,
      neighborSup η z.1 r (P z.2 + (i * r) • v z.2) (v z.2) := by
  have h := (measurable_sum (n := n) hS hη hr hP hv hv1).comp
    (((measurable_const (a := (0 : Plane))).prodMk measurable_fst).prodMk
      (measurable_snd (α := Drift) (β := Y)))
  simpa only [Function.comp_def, zero_add] using h

lemma integrable_sum [IsProbabilityMeasure ν] (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hP : Measurable P) (hv : Measurable v) (hv1 : ∀ q i, |v q i| ≤ 1) (b : Drift) :
    Integrable (fun q => ∑ i ∈ Finset.range n,
      neighborSup η b r (P q + (i * r) • v q) (v q)) ν := by
  obtain ⟨C, hC⟩ := hS.2.1 (η * r)
  refine Integrable.of_bound (C := n * C) ?_ (.of_forall fun q => ?_)
  · exact ((measurable_sum_zero hS hη hr hP hv hv1).comp
      measurable_prodMk_left).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg hS hη hr hv1 b q)]
    refine (Finset.sum_le_card_nsmul _ _ C fun i _ =>
      hC η r b _ _ hη hr le_rfl b.measurable_coe b.norm_value_le (hv1 q)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]

lemma chainAvg_nonneg (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hv1 : ∀ q i, |v q i| ≤ 1) (b : Drift) : 0 ≤ chainAvg η b r n ν P v :=
  integral_nonneg fun q => sum_nonneg hS hη hr hv1 b q

lemma measurable_chainAvg [IsProbabilityMeasure ν] (hS : Density.NeighborSup.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (hP : Measurable P) (hv : Measurable v)
    (hv1 : ∀ q i, |v q i| ≤ 1) : Measurable fun b : Drift => chainAvg η b r n ν P v :=
  ((measurable_sum_zero hS hη hr hP hv hv1).stronglyMeasurable.integral_prod_right').measurable

/-- The average is determined by the drift in an open set with the disks of the chains. -/
lemma chainAvg_cut (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hv1 : ∀ q i, |v q i| ≤ 1) {A : Set Plane} (hA : IsOpen A)
    (hPA : ∀ᵐ q ∂ν, ∀ i < n, ball (P q + ((i : ℝ) * r) • v q) (5 * r) ⊆ A) (b : Drift) :
    chainAvg η (Drift.cut A b) r n ν P v = chainAvg η b r n ν P v := by
  refine integral_congr_ae (hPA.mono fun q hq => Finset.sum_congr rfl fun i hi => ?_)
  exact eq_of_cut_eq ((hS.2.2.2 η r hη hr).1 _ _ (hv1 q))
    (Drift.cut_cut isOpen_ball.measurableSet hA.measurableSet (hq i (Finset.mem_range.1 hi)) b)

/-- The exponential moments, by the inequalities of Jensen and Hölder, §9.2. -/
lemma lintegral_exp_chainAvg_le [IsProbabilityMeasure ν] (hS : Density.NeighborSup.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {C₀ α t β : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (hrt : r ≤ t) (hP : Measurable P) (hv : Measurable v) (hv1 : ∀ q i, |v q i| ≤ 1)
    (hn : 0 < n) (hβ : 0 < β) (hβα : n * β ≤ α) (hN : NeighborBound μ η C₀ α t) :
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * chainAvg η b r n ν P v)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₀ * (n * β))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm := measurable_sum_zero (n := n) hS hη hr hP hv hv1
  have h1 := Bg.ExpJensen.proof Drift Y μ ν (fun b q => β * ∑ i ∈ Finset.range n,
    neighborSup η b r (P q + ((i : ℝ) * r) • v q) (v q)) (hm.const_mul β)
    (.of_forall fun b => (integrable_sum hS hη hr hP hv hv1 b).const_mul β)
  simp only [integral_const_mul] at h1
  refine h1.trans ((lintegral_mono fun q => ?_).trans (by simp :
    ∫⁻ _ : Y, ENNReal.ofReal (Real.exp (C₀ * (n * β))) ∂ν ≤ _))
  have hD : ∀ i : ℕ, Measurable fun b : Drift =>
      neighborSup η b r (P q + ((i : ℝ) * r) • v q) (v q) := fun i =>
    ((hS.2.2.2 η r hη hr).1 _ _ (hv1 q)).mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  have h2 := Bg.ExpHolder.proof Drift ℕ μ (Finset.range n)
    (fun i b => β * neighborSup η b r (P q + ((i : ℝ) * r) • v q) (v q)) (fun _ => (n : ℝ)⁻¹)
    (fun i _ => ((hD i).const_mul β).aemeasurable) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne'])
  simp only [← Finset.mul_sum] at h2
  refine h2.trans ?_
  calc _ ≤ ∏ i ∈ Finset.range n,
        ENNReal.ofReal (Real.exp (C₀ * (n * β))) ^ (n : ℝ)⁻¹ := by
        refine Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow ?_ (by positivity)
        have h3 := lintegral_exp_mono (hD i) (by positivity) hβα
          (hN r hr hrt (P q + ((i : ℝ) * r) • v q) (v q) (hv1 q))
        refine le_trans (le_of_eq (lintegral_congr fun b => ?_)) h3
        rw [div_inv_eq_mul]
        congr 2
        ring
    _ = _ := by
        rw [Finset.prod_const, Finset.card_range, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hn'.ne', ENNReal.rpow_one]

/-- One chain, §9.2. -/
lemma abs_logMean_sub_le (hS : Density.NeighborSup.Stmt) (hR : Density.SolutionRules.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) {V : Set Plane} (hV : IsOpen V) {w : Plane → ℝ}
    (hw : w ∈ posSols η b V) {x u : Plane} (hu : ∀ i, |u i| ≤ 1)
    (h : ∀ i < n, ball (x + ((i : ℝ) * r) • u) (5 * r) ⊆ V) :
    |logMean r x w - logMean r (x + ((n : ℝ) * r) • u) w| ≤
      ∑ i ∈ Finset.range n, neighborSup η b r (x + ((i : ℝ) * r) • u) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := (hS.1 η r b (x + ((n : ℝ) * r) • u) u hη hr b.measurable_coe b.norm_value_le hu).2 w
      ((hR η b b.measurable_coe b.norm_value_le V hV).2.1 _ (h n n.lt_succ_self) isOpen_ball w hw)
    have e : x + ((n : ℝ) * r) • u + r • u = x + (((n + 1 : ℕ) : ℝ) * r) • u := by
      rw [add_assoc, ← add_smul]; push_cast; congr 2; ring
    rw [e] at h1
    exact (abs_sub_le _ _ _).trans
      (add_le_add (ih fun i hi => h i (hi.trans n.lt_succ_self)) h1)

/-- The difference of two averages of `M_r(·; w)`. -/
lemma abs_integral_sub_le [IsProbabilityMeasure ν] (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (hP : Measurable P)
    (hv : Measurable v) (hv1 : ∀ q i, |v q i| ≤ 1) (b : Drift) {V : Set Plane} (hV : IsOpen V)
    {w : Plane → ℝ} (hw : w ∈ posSols η b V)
    (h : ∀ᵐ q ∂ν, ∀ i < n, ball (P q + ((i : ℝ) * r) • v q) (5 * r) ⊆ V) {G G' : Y → ℝ}
    (hG : Integrable G ν) (hG' : Integrable G' ν) (e : ∀ᵐ q ∂ν, G q = logMean r (P q) w)
    (e' : ∀ᵐ q ∂ν, G' q = logMean r (P q + ((n : ℝ) * r) • v q) w) :
    |∫ q, G q ∂ν - ∫ q, G' q ∂ν| ≤ chainAvg η b r n ν P v := by
  rw [← integral_sub hG hG', ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_sum hS hη hr hP hv hv1 b) ?_
  filter_upwards [h, e, e'] with q h1 h2 h3
  rw [h2, h3, Real.norm_eq_abs]
  exact abs_logMean_sub_le hS hR hη hr b hV hw (hv1 q) h1

end

end PlanarDrift.NeighborChain
