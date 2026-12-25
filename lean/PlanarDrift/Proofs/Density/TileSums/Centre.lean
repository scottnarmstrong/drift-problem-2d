module

public import PlanarDrift.Proofs.Density.TileSums.Ring
public import Mathlib.Analysis.Normed.Module.Connected
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The two parts of the variable `Σ(x)` of §9.2, with their measurability jointly in the
point and the drift: the supremum of `|log w(x) - M̄_h(x; w)|`, which is a function of the shifted
drift, and the bound of `|M_{h/16}(y; w) - M_h(a; w)|` by an average of variables `D_{h/16}`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensTiles

/-! ### Shifts -/

private lemma measurable_value_shift :
    Measurable fun p : (Plane × Drift) × Plane => p.1.2 (p.2 + p.1.1) := by
  have h : Measurable fun p : (Plane × Drift) × Plane => (p.1.2, p.2 + p.1.1) :=
    measurable_fst.snd.prodMk (measurable_snd.add measurable_fst.fst)
  have h1 := Drift.measurable_value.comp h
  simp only [Function.comp_def] at h1
  exact h1

private lemma measurable_integral_shift (E : Set Plane) :
    Measurable fun q : Plane × Drift => ∫ x in E, q.2 (x + q.1) :=
  (measurable_value_shift.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict E)).measurable

/-- The shifted drift is measurable jointly in the shift and the drift. -/
lemma measurable_shift (hSig : Drift.Sigma.Stmt) :
    Measurable fun q : Plane × Drift => Drift.shift q.1 q.2 := by
  intro s hs
  have hs' : MeasurableSet[Drift.sigma univ] s := by rw [Drift.sigma_univ]; exact hs
  rw [hSig univ .univ] at hs'
  obtain ⟨t, ht, rfl⟩ := hs'
  have h1 : Measurable fun q : Plane × Drift => restrictField univ (Drift.shift q.1 q.2) := by
    refine Measurable.of_eval fun E => ?_
    have e : (fun q : Plane × Drift => restrictField univ (Drift.shift q.1 q.2) E) =
        fun q => ∫ x in E.1, q.2 (x + q.1) := by
      funext q
      exact integral_congr_ae (ae_restrict_of_ae (Drift.shift_ae_eq q.2 q.1))
    rw [e]
    exact measurable_integral_shift E.1
  exact h1 ht

lemma logMean_shift (r : ℝ) (y x : Plane) (w : Plane → ℝ) :
    logMean r y (fun z => w (z + x)) = logMean r (y + x) w := by
  have hpre : (fun z : Plane => z + x) ⁻¹' openSquare (y + x) r = openSquare y r := by
    ext z
    simp [openSquare]
  have hmp := measurePreserving_add_right (volume : Measure Plane) x
  have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight x)
    (fun z => Real.log (w z)) (openSquare (y + x) r)
  rw [hpre] at h1
  have h2 : volume.real (openSquare y r) = volume.real (openSquare (y + x) r) := by
    rw [measureReal_def, measureReal_def, Triadic.volume_openSquare, Triadic.volume_openSquare]
  rw [logMean, logMean, setAverage_eq, setAverage_eq, h1, h2]

lemma ringLogMean_shift (s : ℝ) (x : Plane) (w : Plane → ℝ) :
    ringLogMean s 0 (fun z => w (z + x)) = ringLogMean s x w := by
  simp only [ringLogMean, sub_zero, logMean_shift]
  have := integral_add_right_eq_self (μ := (volume : Measure Plane))
    (fun y => ringDensity s (y - x) * logMean (s / 16) y w) x
  simpa only [add_sub_cancel_right] using this

/-- The supremum of `|log w(x) - M̄_h(x; w)|` over `𝒫(B_d(x))`. -/
@[expose]
noncomputable def centreSup (η h d : ℝ) (x : Plane) (b : Drift) : ℝ :=
  sSup ((fun w => |Real.log (w x) - ringLogMean h x w|) '' posSols η b (ball x d))

lemma centreSup_shift (hR : Density.SolutionRules.Stmt) (η h d : ℝ) (x : Plane) (b : Drift) :
    centreSup η h d x b = centreSup η h d 0 (Drift.shift x b) := by
  have hm : Measurable fun y => b (y + x) := b.measurable_coe.comp (measurable_add_const x)
  have h1 := ((hR η (fun y => b (y + x)) hm (fun y => b.norm_value_le _) (ball 0 d)
    isOpen_ball).1 _ (Drift.shift_ae_eq b x)).1
  have h2 := fun w => (hR η b b.measurable_coe b.norm_value_le (ball x d) isOpen_ball).2.2.2.1 x w
  have h3 : {y : Plane | y + x ∈ ball x d} = ball 0 d := by
    ext y
    simp [dist_eq_norm]
  rw [h3] at h2
  unfold centreSup
  rw [h1]
  congr 1
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun y => w (y + x), (h2 w).2 hw, ?_⟩
    simp only [ringLogMean_shift, zero_add]
  · rintro ⟨w, hw, rfl⟩
    have e : (fun y => (fun z => w (z - x)) (y + x)) = w := by
      funext y; simp
    refine ⟨fun z => w (z - x), (h2 _).1 (by rw [e]; exact hw), ?_⟩
    have := ringLogMean_shift h x fun z => w (z - x)
    rw [e] at this
    simp only [← this, sub_self]

lemma ring_subset_ball {h : ℝ} (hh : 0 < h) (x : Plane) :
    {y | 2 / 5 * h ≤ dist y x ∧ dist y x ≤ 11 / 10 * h} ⊆ ball x (5 * h) := fun y hy => by
  rw [mem_ball]
  linarith [hy.2]

lemma measurable_centreSup (hSig : Drift.Sigma.Stmt) (hR : Density.SolutionRules.Stmt)
    (hRS : Density.RingSup.Stmt) {η h : ℝ} (hη : 0 ≤ η) (hh : 0 < h) :
    Measurable fun q : Plane × Drift => centreSup η h (5 * h) q.1 q.2 := by
  have h1 : Measurable (centreSup η h (5 * h) 0) :=
    ((hRS η 0 (ball 0 (5 * h)) (fun t => |t|) hη isOpen_ball (isConnected_ball (by positivity))
      isBounded_ball continuous_abs (posSols η) (Or.inl rfl) h hh (ring_subset_ball hh 0)).2
      (mem_ball_self (by positivity))).2.mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
  have e : (fun q : Plane × Drift => centreSup η h (5 * h) q.1 q.2) =
      fun q => centreSup η h (5 * h) 0 (Drift.shift q.1 q.2) :=
    funext fun q => centreSup_shift hR η h (5 * h) q.1 q.2
  rw [e]
  exact h1.comp (measurable_shift hSig)

lemma le_centreSup (hRS : Density.RingSup.Stmt) {η h : ℝ} (hη : 0 ≤ η) (hh : 0 < h) (x : Plane)
    (b : Drift) {w : Plane → ℝ} (hw : w ∈ posSols η b (ball x (5 * h))) :
    |Real.log (w x) - ringLogMean h x w| ≤ centreSup η h (5 * h) x b :=
  le_csSup (((hRS η x (ball x (5 * h)) (fun t => |t|) hη isOpen_ball
    (isConnected_ball (by positivity)) isBounded_ball continuous_abs (posSols η) (Or.inl rfl) h hh
    (ring_subset_ball hh x)).2 (mem_ball_self (by positivity))).1 b) ⟨w, hw, rfl⟩

/-! ### From a small square to a large one -/

open Classical in
/-- The displacement in 48 steps from `y` to the centre of a tile of `□_h(a)`. -/
@[expose]
noncomputable def stepVec (h : ℝ) (a : Plane) (k : Fin 2 → Fin 16) (y : Plane) : Plane :=
  if dist y a < 2 * h then (3 * h)⁻¹ • (subCentre a h 16 k - y) else 0

lemma abs_stepVec_le {h : ℝ} (hh : 0 < h) (a : Plane) (k : Fin 2 → Fin 16) (y : Plane)
    (i : Fin 2) : |stepVec h a k y i| ≤ 1 := by
  rw [stepVec]
  split_ifs with hy
  · refine (Hoelder.abs_apply_le_norm _ i).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
      ← dist_eq_norm]
    have h1 := dist_triangle_right (subCentre a h 16 k) y a
    linarith [dist_subCentre_le a hh k]
  · simp

lemma measurable_stepVec (h : ℝ) (a : Plane) (k : Fin 2 → Fin 16) :
    Measurable (stepVec h a k) :=
  Measurable.ite (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
    (by fun_prop) measurable_const

/-- The sum of variables `D_{h/16}` which bounds `|M_{h/16}(y; w) - M_h(a; w)|`. -/
@[expose]
noncomputable def stepSum (η h : ℝ) (a y : Plane) (b : Drift) : ℝ :=
  ∑ q : (Fin 2 → Fin 16) × Fin 48, ((16 : ℝ) ^ 2)⁻¹ * neighborSup η b (h / 16)
    (y + ((q.2 : ℕ) * (h / 16)) • stepVec h a q.1 y) (stepVec h a q.1 y)

private lemma measurable_step (hS : Density.NeighborSup.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    {V : Plane → Plane} (hV : Measurable V) (hV1 : ∀ y i, |V y i| ≤ 1) (t : ℝ) :
    Measurable fun p : Plane × Drift => neighborSup η p.2 r (p.1 + t • V p.1) (V p.1) := by
  have h1 : Measurable fun p : Plane × Drift =>
      (((⟨V p.1, hV1 p.1⟩ : {v : Plane // ∀ i, |v i| ≤ 1}), p.1 + t • V p.1), p.2) := by
    have h2 : Measurable fun p : Plane × Drift => V p.1 := hV.comp measurable_fst
    exact ((h2.subtype_mk (h := fun p => hV1 p.1)).prodMk
      (measurable_fst.add (h2.const_smul t))).prodMk measurable_snd
  have h3 := (hS.2.2.2 η r hη hr).2.comp h1
  simp only [Function.comp_def] at h3
  exact h3

lemma measurable_stepSum (hS : Density.NeighborSup.Stmt) {η h : ℝ} (hη : 0 ≤ η) (hh : 0 < h)
    (a : Plane) : Measurable fun q : Plane × Drift => stepSum η h a q.1 q.2 :=
  Finset.measurable_sum _ fun q _ => (measurable_step hS hη (by positivity)
    (measurable_stepVec h a q.1) (abs_stepVec_le hh a q.1) _).const_mul _

lemma abs_logMean_sub_le_stepSum (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) {η h : ℝ} (hη : 0 ≤ η) (hh : 0 < h) {a y : Plane}
    (hy : dist y a < 2 * h) {b : Drift} {w : Plane → ℝ}
    (hw : w ∈ posSols η b (ball a (8 * h))) :
    |logMean (h / 16) y w - logMean h a w| ≤ stepSum η h a y b := by
  have hw' := hw
  obtain ⟨⟨p, hp⟩, hw0⟩ := hw'
  have hi : IntegrableOn (fun x => Real.log (w x)) (openSquare a h) :=
    integrableOn_log hp.continuousOn hw0 (closedBall_subset_ball (by linarith))
  have e16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have e48 : ((48 : ℕ) : ℝ) = 48 := by norm_num
  have key : ∀ k : Fin 2 → Fin 16,
      |logMean (h / 16) y w - logMean (h / 16) (subCentre a h 16 k) w| ≤
      ∑ i : Fin 48, neighborSup η b (h / 16)
        (y + ((i : ℕ) * (h / 16)) • stepVec h a k y) (stepVec h a k y) := by
    intro k
    have h1 := abs_logMean_sub_le hS hR (b := b) hη (by positivity : 0 < h / 16) isOpen_ball hw
      (abs_stepVec_le hh a k y) y 48 fun i hi x hx => ?_
    · have e : y + (((48 : ℕ) : ℝ) * (h / 16)) • stepVec h a k y = subCentre a h 16 k := by
        have h1 : 48 * (h / 16) * (3 * h)⁻¹ = 1 := by field_simp; norm_num
        rw [stepVec, ite_eq_left hy, smul_smul, e48, h1, one_smul, add_sub_cancel]
      rw [e, Finset.sum_range] at h1
      exact h1
    · rw [mem_ball] at hx ⊢
      have h2 := dist_triangle4 x (y + (i * (h / 16)) • stepVec h a k y) y a
      have h3 : dist (y + (i * (h / 16)) • stepVec h a k y) y ≤ 9 / 2 * h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h4 : (i : ℝ) ≤ 48 := by exact_mod_cast hi.le
        have h5 := norm_le_of_abs (abs_stepVec_le hh a k y)
        calc (i : ℝ) * (h / 16) * ‖stepVec h a k y‖ ≤ 48 * (h / 16) * (3 / 2 * 1) := by gcongr
          _ = _ := by ring
      linarith
  have e : logMean (h / 16) y w =
      ((16 : ℝ) ^ 2)⁻¹ * ∑ _k : Fin 2 → Fin 16, logMean (h / 16) y w := by
    simp
    ring
  rw [logMean_eq_sum hh (N := 16) (by norm_num) hi, e16, e, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by positivity), stepSum, ← Finset.mul_sum, Fintype.sum_prod_type]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => key k)

/-- The averages of `log w` over small squares are measurable in the centre, near `a`. -/
lemma aestronglyMeasurable_logMean {w : Plane → ℝ} {V S : Set Plane} (hV : IsOpen V)
    (hw : ContinuousOn w V) (h0 : ∀ x ∈ V, 0 < w x) (r : ℝ)
    (hSV : ∀ y ∈ S, openSquare y r ⊆ V) (ν : Measure Plane) (hν : ∀ᵐ y ∂ν, y ∈ S) :
    AEStronglyMeasurable (fun y => logMean r y w) ν := by
  have hF : Measurable (V.indicator fun x => Real.log (w x)) := by
    classical
    rw [← piecewise_eq_indicator]
    exact (continuousOn_log hw h0).measurable_piecewise continuousOn_const hV.measurableSet
  have h1 : Measurable fun y => (volume.real (openSquare 0 r))⁻¹ *
      ∫ x, (openSquare 0 r).indicator 1 (x - y) * V.indicator (fun x => Real.log (w x)) x := by
    refine Measurable.const_mul (StronglyMeasurable.integral_prod_right (ν := volume)
      (f := fun y x : Plane => (openSquare 0 r).indicator 1 (x - y) *
        V.indicator (fun x => Real.log (w x)) x) (Measurable.stronglyMeasurable ?_)).measurable _
    exact ((measurable_one.indicator (NormsGrid.measurableSet_openSquare 0 r)).comp
      (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd)
  refine ⟨_, h1.stronglyMeasurable, hν.mono fun y hy => ?_⟩
  have h2 : volume.real (openSquare y r) = volume.real (openSquare 0 r) := by
    rw [measureReal_def, measureReal_def, Triadic.volume_openSquare, Triadic.volume_openSquare]
  change logMean r y w = _
  rw [logMean, setAverage_eq, h2, smul_eq_mul, ← integral_indicator
      (NormsGrid.measurableSet_openSquare y r)]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h3 : x ∈ openSquare y r ↔ x - y ∈ openSquare 0 r := by simp [openSquare]
  by_cases hx : x ∈ openSquare y r
  · simp [hx, h3.1 hx, hSV y hy hx]
  · simp [hx, mt h3.2 hx]

end PlanarDrift.DensTiles
