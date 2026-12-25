module

public import PlanarDrift.Proofs.Density.Suprema.Averages
public import PlanarDrift.Proofs.Density.Suprema.Measurable
public import Mathlib.Analysis.Normed.Module.Connected

/-! The suprema of functionals over positive solutions which Sections 9 and 10 use:
`Density.RingSup` (§9.2, §9.3), `Density.HarnackRatio` (§4.4) and
`Density.NeighborSup` (§9.2), from the general fact `Density.SupMeasurable`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensitySup

theorem tendsto_apply {V : Set Plane} {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ}
    (h0 : ContinuousOn w₀ V) (h : TendstoLocallyUniformlyOn w w₀ atTop V) (hV : IsOpen V)
    {xs : ℕ → Plane} {x : Plane} (hx : x ∈ V) (hxs : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun n => w n (xs n)) atTop (𝓝 (w₀ x)) :=
  h.tendsto_comp (h0 x hx) hx (by rwa [hV.nhdsWithin_eq hx])

/-- Every measurable field with `|b| ≤ 1` has the solutions of a drift. -/
theorem posSols_ofField (η : ℝ) {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    (V : Set Plane) : posSols η (Drift.ofField b) V = posSols η b V :=
  posSols_congr (ae_restrict_of_ae
    (Drift.ofField_ae_eq hbm.aestronglyMeasurable (ae_of_all _ hb)))

theorem image_shift {F G : (Plane → ℝ) → ℝ} (z : Plane) (h : ∀ w, F (fun x => w (x + z)) = G w)
    (η : ℝ) (b : Plane → Plane) (V : Set Plane) :
    F '' posSols η (fun x => b (x + z)) {x | x + z ∈ V} = G '' posSols η b V := by
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : w = fun x => (fun y => w (y - z)) (x + z) := by
      funext x
      simp
    refine ⟨fun y => w (y - z), (mem_sols_shift z).1.1 (by rwa [e] at hw), ?_⟩
    rw [← h]
    simp
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun x => w (x + z), (mem_sols_shift z).1.2 hw, h w⟩

theorem ball_shift (x z : Plane) (r : ℝ) : {t | t + z ∈ ball (x + z) r} = ball x r := by
  ext t
  simp

/-- The general fact for one functional and one field. -/
theorem bddAbove_image (hS : Density.SupMeasurable.Stmt) {η : ℝ} {V : Set Plane}
    {Φ : (Plane → ℝ) → ℝ} (hη : 0 ≤ η) (hV : IsOpen V) (hc : IsConnected V)
    (hVb : Bornology.IsBounded V)
    (hhom : ∀ (w : Plane → ℝ) (c : ℝ), ContinuousOn w V → (∀ x ∈ V, 0 < w x) → 0 < c →
      Φ (fun x => c * w x) = Φ w)
    (hcont : ∀ (w : ℕ → Plane → ℝ) (w₀ : Plane → ℝ),
      (∀ n, ContinuousOn (w n) V ∧ ∀ x ∈ V, 0 < w n x) → ContinuousOn w₀ V →
      (∀ x ∈ V, 0 < w₀ x) → TendstoLocallyUniformlyOn w w₀ atTop V →
      Tendsto (fun n => Φ (w n)) atTop (𝓝 (Φ w₀)))
    {sols : (Plane → Plane) → Set Plane → Set (Plane → ℝ)}
    (hs : sols = posSols η ∨ sols = fluxSols η) :
    (∀ b : Drift, (sols b V).Nonempty ∧ BddAbove (Φ '' sols b V)) ∧
      Measurable[Drift.sigma V] fun b : Drift => sSup (Φ '' sols b V) := by
  obtain ⟨h1, h2, -⟩ := hS Unit η V (fun _ => Φ) hη hV hc hVb (fun _ => hhom)
    (fun _ _ w w₀ _ => hcont w w₀) sols hs
  exact ⟨fun b => ⟨(h1 b).1, (h1 b).2 ()⟩, h2 ()⟩

/-! ### The Harnack ratio -/

/-- The functional of the Harnack ratio. -/
@[expose] noncomputable def ratio (x y : Plane) (w : Plane → ℝ) : ℝ := max (w x / w y) (w y / w x)

theorem ratio_const_mul (x y : Plane) (w : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    ratio x y (fun x => c * w x) = ratio x y w := by
  simp only [ratio, mul_div_mul_left _ _ hc.ne']

theorem tendsto_ratio {V : Set Plane} (hV : IsOpen V) {x y : Plane} (hx : x ∈ V) (hy : y ∈ V)
    {ys : ℕ → Plane} (hys : Tendsto ys atTop (𝓝 y)) {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ}
    (h0 : ContinuousOn w₀ V) (hpos : ∀ x ∈ V, 0 < w₀ x)
    (h : TendstoLocallyUniformlyOn w w₀ atTop V) :
    Tendsto (fun n => ratio x (ys n) (w n)) atTop (𝓝 (ratio x y w₀)) := by
  have h1 := tendsto_apply h0 h hV hx tendsto_const_nhds
  have h2 := tendsto_apply h0 h hV hy hys
  exact (h1.div h2 (hpos y hy).ne').max (h2.div h1 (hpos x hx).ne')

theorem harnackRatio_eq (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y : Plane) :
    harnackRatio η b r x y = sSup (ratio x y '' posSols η b (ball x (3 * r))) := rfl

theorem harnackRatio_shift (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y z : Plane) :
    harnackRatio η (fun t => b (t + z)) r x y = harnackRatio η b r (x + z) (y + z) := by
  rw [harnackRatio_eq, harnackRatio_eq, ← image_shift (F := ratio x y)
    (G := ratio (x + z) (y + z)) z (fun _ => rfl) η b, ball_shift]

theorem harnackRatio_congr {η : ℝ} {b b' : Plane → Plane} (h : b' =ᵐ[volume] b) (r : ℝ)
    (x y : Plane) : harnackRatio η b' r x y = harnackRatio η b r x y := by
  rw [harnackRatio_eq, harnackRatio_eq, posSols_congr (ae_restrict_of_ae h)]

theorem harnackRatio_facts (hS : Density.SupMeasurable.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    {x y : Plane} (hxy : dist x y ≤ r) :
    (∀ b : Drift, (posSols η b (ball x (3 * r))).Nonempty ∧
      BddAbove (ratio x y '' posSols η b (ball x (3 * r)))) ∧
      Measurable[Drift.sigma (ball x (3 * r))] fun b : Drift => harnackRatio η b r x y := by
  have hx : x ∈ ball x (3 * r) := mem_ball_self (by linarith)
  have hy : y ∈ ball x (3 * r) := by
    rw [mem_ball, dist_comm]
    linarith
  exact bddAbove_image hS hη isOpen_ball (isConnected_ball (by linarith)) isBounded_ball
    (fun w c _ _ hc => ratio_const_mul x y w hc)
    (fun w w₀ _ h0 hpos h => tendsto_ratio isOpen_ball hx hy tendsto_const_nhds h0 hpos h)
    (Or.inl rfl)

/-! ### Neighbouring squares -/

/-- The functional of `D_r(y, v)`. -/
@[expose] noncomputable def increment (r : ℝ) (y v : Plane) (w : Plane → ℝ) : ℝ :=
  |logMean r y w - logMean r (y + r • v) w|

theorem square_subset_five {r : ℝ} {y v : Plane} (hr : 0 < r) (hv : ∀ i, |v i| ≤ 1) :
    openSquare (y + r • v) r ⊆ ball y (5 / 2 * r) := fun z hz => by
  have h : ∀ i, |z i - y i| ≤ 3 / 2 * r := fun i => by
    have h1 := hz i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 : |r * v i| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (hv i)
    calc |z i - y i| = |(z i - (y i + r * v i)) + r * v i| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 / 2 * r := by linarith
  rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' (by linarith)]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  nlinarith [mul_pos hr hr]

theorem square_subset_five' {r : ℝ} {y : Plane} (hr : 0 < r) :
    openSquare y r ⊆ ball y (5 / 2 * r) := by
  simpa using square_subset_five (y := y) (v := 0) hr (by simp)

theorem increment_const_mul {r : ℝ} (hr : 0 < r) {y v : Plane} (hv : ∀ i, |v i| ≤ 1)
    {w : Plane → ℝ} (hw : ContinuousOn w (ball y (5 * r))) (hpos : ∀ x ∈ ball y (5 * r), 0 < w x)
    {c : ℝ} (hc : 0 < c) : increment r y v (fun x => c * w x) = increment r y v w := by
  have hsub : closedBall y (5 / 2 * r) ⊆ ball y (5 * r) := closedBall_subset_ball (by linarith)
  have hK := isCompact_closedBall y (5 / 2 * r)
  have hp : ∀ x ∈ closedBall y (5 / 2 * r), 0 < w x := fun x hx => hpos x (hsub hx)
  rw [increment, increment, logMean_const_mul hK (hw.mono hsub) hp hc hr
    ((square_subset_five' hr).trans ball_subset_closedBall), logMean_const_mul hK (hw.mono hsub) hp
    hc hr ((square_subset_five hr hv).trans ball_subset_closedBall), add_sub_add_left_eq_sub]

theorem tendsto_increment {r : ℝ} (hr : 0 < r) {y v : Plane} (hv : ∀ i, |v i| ≤ 1)
    {vs : ℕ → Plane} (hvs : ∀ n i, |vs n i| ≤ 1) (hlim : Tendsto vs atTop (𝓝 v))
    {w : ℕ → Plane → ℝ} {w₀ : Plane → ℝ}
    (hw : ∀ n, ContinuousOn (w n) (ball y (5 * r)) ∧ ∀ x ∈ ball y (5 * r), 0 < w n x)
    (h0 : ContinuousOn w₀ (ball y (5 * r))) (hpos : ∀ x ∈ ball y (5 * r), 0 < w₀ x)
    (h : TendstoLocallyUniformlyOn w w₀ atTop (ball y (5 * r))) :
    Tendsto (fun n => increment r y (vs n) (w n)) atTop (𝓝 (increment r y v w₀)) := by
  have hsub : closedBall y (5 / 2 * r) ⊆ ball y (5 * r) := closedBall_subset_ball (by linarith)
  have hK := isCompact_closedBall y (5 / 2 * r)
  have s1 := (square_subset_five' (y := y) hr).trans ball_subset_closedBall
  exact ((tendsto_logMean isOpen_ball hK hsub hw h0 hpos h hr tendsto_const_nhds (fun _ => s1)
    s1).sub (tendsto_logMean isOpen_ball hK hsub hw h0 hpos h hr
      (tendsto_const_nhds.add (tendsto_const_nhds.smul hlim))
      (fun n => (square_subset_five hr (hvs n)).trans ball_subset_closedBall)
      ((square_subset_five hr hv).trans ball_subset_closedBall))).abs

theorem neighborSup_eq (η : ℝ) (b : Plane → Plane) (r : ℝ) (y v : Plane) :
    neighborSup η b r y v = sSup (increment r y v '' posSols η b (ball y (5 * r))) := rfl

theorem neighborSup_shift (η : ℝ) (b : Plane → Plane) (r : ℝ) (y v z : Plane) :
    neighborSup η (fun t => b (t + z)) r y v = neighborSup η b r (y + z) v := by
  have h : ∀ (a : Plane) (w : Plane → ℝ), logMean r a (fun x => w (x + z)) =
      logMean r (a + z) w := fun a w => by
    rw [logMean, logMean, average_shift _ a, average_shift _ (a + z)]
    simp only [add_assoc]
  rw [neighborSup_eq, neighborSup_eq, ← image_shift (F := increment r y v)
    (G := increment r (y + z) v) z (fun w => ?_) η b, ball_shift]
  rw [increment, increment, h, h, add_right_comm]

theorem neighborSup_congr {η : ℝ} {b b' : Plane → Plane} (h : b' =ᵐ[volume] b) (r : ℝ)
    (y v : Plane) : neighborSup η b' r y v = neighborSup η b r y v := by
  rw [neighborSup_eq, neighborSup_eq, posSols_congr (ae_restrict_of_ae h)]

theorem neighborSup_facts (hS : Density.SupMeasurable.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    {y v : Plane} (hv : ∀ i, |v i| ≤ 1) :
    (∀ b : Drift, (posSols η b (ball y (5 * r))).Nonempty ∧
      BddAbove (increment r y v '' posSols η b (ball y (5 * r)))) ∧
      Measurable[Drift.sigma (ball y (5 * r))] fun b : Drift => neighborSup η b r y v :=
  bddAbove_image hS hη isOpen_ball (isConnected_ball (by linarith)) isBounded_ball
    (fun _ _ hw hpos hc => increment_const_mul hr hv hw hpos hc)
    (fun _ _ hw h0 hpos h => tendsto_increment hr hv (fun _ => hv) tendsto_const_nhds hw h0 hpos h)
    (Or.inl rfl)

end DensitySup

open DensitySup

/-- `u.s910.meas`, the instances with the averages `M̄_s`. -/
theorem Density.RingSup.proof_of (hS : Density.SupMeasurable.Stmt) : Density.RingSup.Stmt := by
  intro η y V f hη hV hc hVb hf sols hs t ht htV
  refine ⟨fun s hs0 hsV => ?_, fun hy => ?_⟩
  · have h := bddAbove_image hS (Φ := fun w => f (ringLogMean s y w - ringLogMean t y w)) hη hV hc
      hVb (fun w c hw hpos hc' => ?_) (fun w w₀ hw h0 hpos h => ?_) hs
    · exact ⟨fun b => (h.1 b).2, h.2⟩
    · rw [ringLogMean_const_mul hs0 (hw.mono hsV) (fun x hx => hpos x (hsV hx)) hc',
        ringLogMean_const_mul ht (hw.mono htV) (fun x hx => hpos x (htV hx)) hc',
        add_sub_add_left_eq_sub]
    · exact (hf.tendsto _).comp ((tendsto_ringLogMean hV hs0 hsV hw h0 hpos h).sub
        (tendsto_ringLogMean hV ht htV hw h0 hpos h))
  · have h := bddAbove_image hS (Φ := fun w => f (Real.log (w y) - ringLogMean t y w)) hη hV hc
      hVb (fun w c hw hpos hc' => ?_) (fun w w₀ hw h0 hpos h => ?_) hs
    · exact ⟨fun b => (h.1 b).2, h.2⟩
    · simp only
      rw [Real.log_mul hc'.ne' (hpos y hy).ne', ringLogMean_const_mul ht (hw.mono htV)
        (fun x hx => hpos x (htV hx)) hc', add_sub_add_left_eq_sub]
    · exact (hf.tendsto _).comp (((tendsto_apply h0 h hV hy tendsto_const_nhds).log
        (hpos y hy).ne').sub (tendsto_ringLogMean hV ht htV hw h0 hpos h))

/-- `x.s910.H`, the Harnack ratio. -/
theorem Density.HarnackRatio.proof_of (hS : Density.SupMeasurable.Stmt) :
    Density.HarnackRatio.Stmt := by
  have hne : ∀ (η r : ℝ) (b : Plane → Plane) (x y : Plane), 0 ≤ η → 0 < r → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → dist x y ≤ r → (posSols η b (ball x (3 * r))).Nonempty ∧
        BddAbove (ratio x y '' posSols η b (ball x (3 * r))) := by
    intro η r b x y hη hr hbm hb hxy
    have h := (harnackRatio_facts hS hη hr hxy).1 (Drift.ofField b)
    rwa [posSols_ofField η hbm hb] at h
  refine ⟨fun η r b x y hη hr hbm hb hxy => ?_, fun A => ?_, fun η r b x y z => ?_,
    fun η r hη hr => ⟨fun x y hxy => (harnackRatio_facts hS hη hr hxy).2, ?_⟩⟩
  · have hx : x ∈ ball x (3 * r) := mem_ball_self (by linarith)
    have hy : y ∈ ball x (3 * r) := by
      rw [mem_ball, dist_comm]
      linarith
    obtain ⟨⟨w, hw⟩, hbd⟩ := hne η r b x y hη hr hbm hb hxy
    have hle : ∀ w ∈ posSols η b (ball x (3 * r)), ratio x y w ≤ harnackRatio η b r x y :=
      fun w hw => le_csSup hbd (mem_image_of_mem _ hw)
    refine ⟨le_trans ?_ (hle w hw), fun w hw => ?_⟩
    · have h1 := hw.2 x hx
      have h2 := hw.2 y hy
      rcases le_total (w x) (w y) with h | h
      · exact ((one_le_div h1).2 h).trans (le_max_right _ _)
      · exact ((one_le_div h2).2 h).trans (le_max_left _ _)
    · exact ⟨(div_le_iff₀ (hw.2 y hy)).1 ((le_max_left _ _).trans (hle w hw)),
        (div_le_iff₀ (hw.2 x hx)).1 ((le_max_right _ _).trans (hle w hw))⟩
  · obtain ⟨C, hC⟩ := harnack_disk (3 / 2 * A)
    refine ⟨C, fun η r b x y hη hr hA hbm hb hxy => ?_⟩
    rw [harnackRatio_eq]
    refine csSup_le ((hne η r b x y hη hr hbm hb hxy).1.image _) ?_
    rintro _ ⟨w, ⟨⟨p, hp⟩, hpos⟩, rfl⟩
    have e : 2 * (3 / 2 * r) = 3 * r := by ring
    have h := hC η (3 / 2 * r) b x w p hη (by linarith) (by nlinarith) hbm hb (by rwa [e])
      fun x hx => (hpos x (by rwa [e] at hx)).le
    have hx' : x ∈ ball x (3 / 2 * r) := mem_ball_self (by linarith)
    have hy' : y ∈ ball x (3 / 2 * r) := by
      rw [mem_ball, dist_comm]
      linarith
    have hsub : ball x (3 / 2 * r) ⊆ ball x (3 * r) := ball_subset_ball (by linarith)
    exact max_le ((div_le_iff₀ (hpos y (hsub hy'))).2 (h x hx' y hy'))
      ((div_le_iff₀ (hpos x (hsub hx'))).2 (h y hy' x hx'))
  · rw [harnackRatio_congr (Drift.shift_ae_eq b z), harnackRatio_shift]
  · have h0 : (0 : Plane) ∈ ball (0 : Plane) (3 * r) := mem_ball_self (by linarith)
    have hv : ∀ v : closedBall (0 : Plane) r, (v : Plane) ∈ ball (0 : Plane) (3 * r) := fun v =>
      closedBall_subset_ball (by linarith) v.2
    have h := (hS (closedBall (0 : Plane) r) η (ball 0 (3 * r)) (fun v => ratio 0 (v : Plane)) hη
      isOpen_ball (isConnected_ball (by linarith)) isBounded_ball
      (fun v w c _ _ hc => ratio_const_mul 0 v w hc)
      (fun v v₀ w w₀ hlim _ h1 hpos h => tendsto_ratio isOpen_ball h0 (hv v₀)
        ((continuous_subtype_val.tendsto v₀).comp hlim) h1 hpos h) (posSols η) (Or.inl rfl)).2.2
    convert h using 1
    funext q
    have e := harnackRatio_shift η q.2 r 0 q.1.1 q.1.2
    rw [zero_add, add_comm _ q.1.2] at e
    exact e.symm

/-- `x.s910.D`, the supremum `D_r(y, v)`. -/
theorem Density.NeighborSup.proof_of (hS : Density.SupMeasurable.Stmt) :
    Density.NeighborSup.Stmt := by
  have hne : ∀ (η r : ℝ) (b : Plane → Plane) (y v : Plane), 0 ≤ η → 0 < r → Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → (∀ i, |v i| ≤ 1) → (posSols η b (ball y (5 * r))).Nonempty ∧
        BddAbove (increment r y v '' posSols η b (ball y (5 * r))) := by
    intro η r b y v hη hr hbm hb hv
    have h := (neighborSup_facts hS (y := y) hη hr hv).1 (Drift.ofField b)
    rwa [posSols_ofField η hbm hb] at h
  refine ⟨fun η r b y v hη hr hbm hb hv => ⟨Real.sSup_nonneg ?_, fun w hw =>
    le_csSup (hne η r b y v hη hr hbm hb hv).2 (mem_image_of_mem _ hw)⟩, fun A => ?_,
    fun η r b y v z => ?_, fun η r hη hr => ⟨fun y v hv => (neighborSup_facts hS hη hr hv).2, ?_⟩⟩
  · rintro _ ⟨w, -, rfl⟩
    exact abs_nonneg _
  · obtain ⟨C, hC⟩ := harnack_disk (5 / 2 * A)
    refine ⟨2 * Real.log (max C 1), fun η r b y v hη hr hA hbm hb hv => ?_⟩
    rw [neighborSup_eq]
    refine csSup_le ((hne η r b y v hη hr hbm hb hv).1.image _) ?_
    rintro _ ⟨w, ⟨⟨p, hp⟩, hpos⟩, rfl⟩
    have e : 2 * (5 / 2 * r) = 5 * r := by ring
    have h := hC η (5 / 2 * r) b y w p hη (by linarith) (by nlinarith) hbm hb (by rwa [e])
      fun x hx => (hpos x (by rwa [e] at hx)).le
    have hy' : y ∈ ball y (5 / 2 * r) := mem_ball_self (by linarith)
    have hsub : closedBall y (5 / 2 * r) ⊆ ball y (5 * r) := closedBall_subset_ball (by linarith)
    have hsub' : ball y (5 / 2 * r) ⊆ ball y (5 * r) := ball_subset_ball (by linarith)
    have hm : 0 < max C 1 := lt_max_of_lt_right one_pos
    have hcmp : ∀ a ∈ ball y (5 / 2 * r), ∀ a' ∈ ball y (5 / 2 * r),
        Real.log (w a) ≤ Real.log (max C 1) + Real.log (w a') := fun a ha a' ha' => by
      rw [← Real.log_mul hm.ne' (hpos a' (hsub' ha')).ne']
      exact Real.log_le_log (hpos a (hsub' ha)) ((h a ha a' ha').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos a' (hsub' ha')).le))
    have hav : ∀ a : Plane, openSquare a r ⊆ ball y (5 / 2 * r) →
        |logMean r a w - Real.log (w y)| ≤ Real.log (max C 1) := fun a ha =>
      abs_average_sub_const_le hr (integrableOn_square (isCompact_closedBall y (5 / 2 * r))
        (continuousOn_log (hp.continuousOn.mono hsub) fun x hx => hpos x (hsub hx))
        (ha.trans ball_subset_closedBall)) fun x hx => by
          rw [abs_sub_le_iff]
          constructor
          · linarith [hcmp x (ha hx) y hy']
          · linarith [hcmp y hy' x (ha hx)]
    have h1 := abs_sub_le_iff.1 (hav _ (square_subset_five' hr))
    have h2 := abs_sub_le_iff.1 (hav _ (square_subset_five hr hv))
    rw [increment, abs_sub_le_iff]
    constructor <;> linarith
  · rw [neighborSup_congr (Drift.shift_ae_eq b z), neighborSup_shift]
  · have h := (hS {v : Plane // ∀ i, |v i| ≤ 1} η (ball 0 (5 * r))
      (fun v => increment r 0 (v : Plane)) hη isOpen_ball (isConnected_ball (by linarith))
      isBounded_ball (fun v _ _ hw hpos hc => increment_const_mul hr v.2 hw hpos hc)
      (fun v v₀ _ _ hlim hw h1 hpos h => tendsto_increment hr v₀.2 (fun n => (v n).2)
        ((continuous_subtype_val.tendsto v₀).comp hlim) hw h1 hpos h) (posSols η)
      (Or.inl rfl)).2.2
    convert h using 1
    funext q
    have e := neighborSup_shift η q.2 r 0 q.1.1 q.1.2
    rw [zero_add] at e
    exact e.symm

end PlanarDrift
