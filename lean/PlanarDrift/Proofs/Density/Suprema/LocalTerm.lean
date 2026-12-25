module

public import PlanarDrift.Proofs.Density.Suprema.Averages
public import PlanarDrift.Proofs.Density.Suprema.LocalSol
public import PlanarDrift.Proofs.Density.Suprema.Measurable
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Bg.Basic.Disk

/-! `x.s910.Gamma`, the local terms `Γ_a(w)` and `Γ_a^F` (§9.2), with `localSol` in place of
`w_a` (difference V7). Proof of `Density.LocalTerm.Stmt`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensitySup

open RatiosA (ringDensity_nonneg)

/-! ### The oscillation -/

theorem integrable_ring_mul {a : Plane} {h : ℝ} (hh : 0 < h) {w : Plane → ℝ}
    (hw : ContinuousOn w (closedBall a h)) : Integrable fun x => ringDensity h (x - a) * w x := by
  have h1 : ContinuousOn (fun x => ringDensity h (x - a) * w x) (closedBall a h) :=
    ((continuous_ringDensity h).comp (continuous_id.sub continuous_const)).continuousOn.mul hw
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    (h1.integrableOn_compact (isCompact_closedBall a h))
  have h2 := (ringDensity_support hh (left_ne_zero_of_mul hx)).2
  rw [mem_closedBall, dist_eq_norm]
  exact h2.le

theorem ring_mul_mono {a : Plane} {h : ℝ} (hh : 0 < h) {w w' : Plane → ℝ}
    (hw : ContinuousOn w (closedBall a h)) (hw' : ContinuousOn w' (closedBall a h))
    (hle : ∀ x ∈ ball a h, w x ≤ w' x) :
    ∫ x, ringDensity h (x - a) * w x ≤ ∫ x, ringDensity h (x - a) * w' x := by
  refine integral_mono (integrable_ring_mul hh hw) (integrable_ring_mul hh hw') fun x => ?_
  by_cases h0 : ringDensity h (x - a) = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left (hle x ?_) (ringDensity_nonneg _ _)
    rw [mem_ball, dist_eq_norm]
    exact (ringDensity_support hh h0).2

theorem ring_mul_pos {a : Plane} {h : ℝ} (hh : 0 < h) {w : Plane → ℝ}
    (hw : ContinuousOn w (closedBall a h)) (hpos : ∀ x ∈ closedBall a h, 0 < w x) :
    0 < ∫ x, ringDensity h (x - a) * w x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall a h).exists_isMinOn
    ⟨a, mem_closedBall_self hh.le⟩ hw
  refine (hpos x₀ hx₀).trans_le ?_
  have h1 := ring_mul_mono hh (w := fun _ => w x₀) continuousOn_const hw fun x hx =>
    hmin (ball_subset_closedBall hx)
  rwa [integral_mul_const, integral_ringDensity hh, one_mul] at h1

theorem logGap_sub_le {h : ℝ} {a : Plane} {w w' : Plane → ℝ} {m M : ℝ} (hh : 0 < h)
    (hw : ContinuousOn w (closedBall a h)) (hw' : ContinuousOn w' (closedBall a h))
    (hpos : ∀ x ∈ closedBall a h, 0 < w x ∧ 0 < w' x)
    (hb : ∀ x ∈ ball a h, m ≤ Real.log (w x / w' x) ∧ Real.log (w x / w' x) ≤ M) :
    |logGap h a w - logGap h a w'| ≤ M - m := by
  have p1 := fun x hx => (hpos x hx).1
  have p2 := fun x hx => (hpos x hx).2
  have hl : ∀ x ∈ ball a h, Real.log (w x / w' x) = Real.log (w x) - Real.log (w' x) :=
    fun x hx => Real.log_div (p1 x (ball_subset_closedBall hx)).ne'
      (p2 x (ball_subset_closedBall hx)).ne'
  have e1 := ring_mul_pos hh hw p1
  have e2 := ring_mul_pos hh hw' p2
  -- the logarithms of the averages
  have a1 : m + Real.log (∫ x, ringDensity h (x - a) * w' x) ≤
      Real.log (∫ x, ringDensity h (x - a) * w x) := by
    rw [← Real.log_exp m, ← Real.log_mul (Real.exp_pos m).ne' e2.ne']
    refine Real.log_le_log (mul_pos (Real.exp_pos _) e2) ?_
    have h1 := ring_mul_mono hh (w := fun x => Real.exp m * w' x) (continuousOn_const.mul hw') hw
      fun x hx => by
        have hx' := ball_subset_closedBall hx
        rw [← le_div_iff₀ (p2 x hx'), ← Real.le_log_iff_exp_le (div_pos (p1 x hx') (p2 x hx'))]
        exact (hb x hx).1
    simpa only [mul_left_comm _ (Real.exp m), integral_const_mul] using h1
  have a2 : Real.log (∫ x, ringDensity h (x - a) * w x) ≤
      M + Real.log (∫ x, ringDensity h (x - a) * w' x) := by
    conv_rhs => rw [← Real.log_exp M]
    rw [← Real.log_mul (Real.exp_pos M).ne' e2.ne']
    refine Real.log_le_log e1 ?_
    have h1 := ring_mul_mono hh (w' := fun x => Real.exp M * w' x) hw (continuousOn_const.mul hw')
      fun x hx => by
        have hx' := ball_subset_closedBall hx
        rw [← div_le_iff₀ (p2 x hx'), ← Real.log_le_iff_le_exp (div_pos (p1 x hx') (p2 x hx'))]
        exact (hb x hx).2
    simpa only [mul_left_comm _ (Real.exp M), integral_const_mul] using h1
  -- the averages of the logarithms
  have hsq : openSquare a h ⊆ closedBall a h :=
    (square_subset_ball _ hh).trans ball_subset_closedBall
  have hK := isCompact_closedBall a h
  have i1 := integrableOn_square hK (continuousOn_log hw p1) hsq
  have i2 := integrableOn_square hK (continuousOn_log hw' p2) hsq
  have e3 : logMean h a w - logMean h a w' =
      ⨍ x in openSquare a h, (Real.log (w x) - Real.log (w' x)) := by
    rw [logMean, logMean, setAverage_eq, setAverage_eq, setAverage_eq, integral_sub i1 i2,
      smul_sub]
  have a3 : |(logMean h a w - logMean h a w') - (m + M) / 2| ≤ (M - m) / 2 := by
    rw [e3]
    refine abs_average_sub_const_le hh (i1.sub i2) fun x hx => ?_
    have h1 := hb x (square_subset_ball _ hh hx)
    rw [hl x (square_subset_ball _ hh hx)] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨a4, a5⟩ := abs_le.1 a3
  rw [logGap, logGap, abs_le]
  constructor <;> linarith

/-! ### Shifts and locality -/

theorem memLp_source (t : ℝ) (a : Plane) :
    MemLp ((ball a t)ᶜ.indicator (1 : Plane → ℝ)) 2 (volume.restrict (ball a (2 * t))) :=
  memLp_indicator_one isBounded_ball measurableSet_ball.compl

theorem localSol_shift (hF : Killed.Affine.Stmt) {η : ℝ} {b : Plane → Plane} (hbm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) (t : ℝ) (a z x : Plane) :
    localSol η (fun y => b (y + z)) t a x = localSol η b t (a + z) (x + z) := by
  have h := (hF (ball (a + z) (2 * t)) η 0 1 b (fun y => b (y + z)) (LinearIsometryEquiv.refl ℝ _)
    z isOpen_ball (Or.inr ⟨le_rfl, isBounded_ball⟩) one_pos hbm hb (by
      funext y
      rw [one_smul, add_comm]
      rfl)).2.1 _ x (memLp_source t (a + z))
  have e1 : ∀ y : Plane, z + (1 : ℝ) • (LinearIsometryEquiv.refl ℝ Plane) y = y + z := fun y => by
    simp [add_comm]
  have e2 : (fun y : Plane => y + z) ⁻¹' ball (a + z) (2 * t) = ball a (2 * t) := by
    ext y
    simp
  have e3 : (fun y : Plane => (ball (a + z) t)ᶜ.indicator (1 : Plane → ℝ) (y + z)) =
      (ball a t)ᶜ.indicator 1 := by
    funext y
    by_cases hy : y ∈ ball a t
    · have : y + z ∈ ball (a + z) t := by simpa using hy
      simp [hy, this]
    · have : y + z ∉ ball (a + z) t := by simpa using hy
      simp [hy, this]
  simp only [e1, e2, e3, one_pow, one_mul, mul_zero] at h
  exact h.symm

theorem localSol_congr {η : ℝ} {b b' : Plane → Plane} (h : b =ᵐ[volume] b') (t : ℝ) (a : Plane) :
    localSol η b t a = localSol η b' t a := by
  funext y
  simp only [localSol, killedAdjoint, killedDensity_congr h]

theorem localTerm_shift (hF : Killed.Affine.Stmt) {η : ℝ} (b : Drift) (F h : ℝ) (a z : Plane) :
    localTerm η (Drift.shift z b) F h a = localTerm η b F h (a + z) := by
  rw [localTerm, localTerm, localSol_congr (Drift.shift_ae_eq b z)]
  have e : localSol η (fun x => b (x + z)) (F * h) a =
      fun x => localSol η b (F * h) (a + z) (x + z) :=
    funext fun x => localSol_shift hF b.measurable_coe b.norm_value_le (F * h) a z x
  rw [e, logGap, logGap, logMean, logMean, average_shift _ a, average_shift _ (a + z),
    ← integral_add_right_eq_self (μ := volume) (fun x => ringDensity h (x - (a + z)) *
      localSol η b (F * h) (a + z) x) z]
  simp only [add_assoc, add_sub_add_right_eq_sub]

theorem localTerm_congr (hL : Killed.Local.Stmt) {η F h : ℝ} {a : Plane} (b b' : Drift)
    (hbb : ∀ᵐ x ∂volume.restrict (ball a (2 * (F * h))), b x = b' x) :
    localTerm η b F h a = localTerm η b' F h a := by
  rw [localTerm, localTerm, localSol, localSol, (hL (ball a (2 * (F * h))) η 0 b b' isOpen_ball
    (Or.inr ⟨le_rfl, isBounded_ball⟩) b.measurable_coe b.norm_value_le b'.measurable_coe
    b'.norm_value_le hbb).2 _ (memLp_source (F * h) a)]

/-! ### Measurability -/

theorem measurable_localTerm_zero (hC : Killed.Continuous.Stmt) {η F h : ℝ} (hF : 1 ≤ F)
    (hh : 0 < h) : Measurable fun b : Drift => localTerm η b F h 0 := by
  set U := ball (0 : Plane) (2 * (F * h)) with hU
  have hFh : h ≤ F * h := le_mul_of_one_le_left hh.le hF
  have hc := (hC U η 0 isOpen_ball (Or.inr ⟨le_rfl, isBounded_ball⟩) _ (memLp_source (F * h) 0) _
    (Or.inr rfl)).1
  have hsU : MeasurableSet ((univ : Set Drift) ×ˢ U) := MeasurableSet.univ.prod measurableSet_ball
  -- the solution, set to zero outside the disk
  have hm : Measurable (((univ : Set Drift) ×ˢ U).indicator fun q : Drift × Plane =>
      localSol η q.1 (F * h) 0 q.2) := by
    have h1 : Measurable ((univ ×ˢ U).domRestrict fun q : Drift × Plane =>
        localSol η q.1 (F * h) 0 q.2) := (continuousOn_iff_continuous_domRestrict.1 hc).measurable
    refine measurable_of_measurable_union_cover _ _ hsU hsU.compl (by simp) ?_ ?_
    · convert h1 using 1
      funext q
      exact indicator_of_mem q.2 _
    · convert measurable_const (a := (0 : ℝ)) using 1
      funext q
      exact indicator_of_notMem q.2 _
  have hin : ∀ (b : Drift) (x : Plane), x ∈ U → ((univ : Set Drift) ×ˢ U).indicator
      (fun q : Drift × Plane => localSol η q.1 (F * h) 0 q.2) (b, x) =
        localSol η b (F * h) 0 x := fun b x hx =>
    indicator_of_mem (show (b, x) ∈ (univ : Set Drift) ×ˢ U from ⟨mem_univ _, hx⟩) _
  have hsub : ball (0 : Plane) h ⊆ U := ball_subset_ball (by linarith)
  have m1 : StronglyMeasurable (Function.uncurry fun (b : Drift) (x : Plane) =>
      ringDensity h (x - 0) * ((univ : Set Drift) ×ˢ U).indicator
        (fun q : Drift × Plane => localSol η q.1 (F * h) 0 q.2) (b, x)) :=
    ((((continuous_ringDensity h).comp (continuous_id.sub continuous_const)).measurable.comp
      measurable_snd).mul hm).stronglyMeasurable
  have m2 : StronglyMeasurable (Function.uncurry fun (b : Drift) (x : Plane) =>
      Real.log (((univ : Set Drift) ×ˢ U).indicator
        (fun q : Drift × Plane => localSol η q.1 (F * h) 0 q.2) (b, x))) :=
    hm.log.stronglyMeasurable
  have m3 := (m1.integral_prod_right (ν := volume)).measurable.log.sub
    ((m2.integral_prod_right (ν := volume.restrict (openSquare 0 h))).measurable.const_smul
      (volume.real (openSquare (0 : Plane) h))⁻¹)
  convert m3 using 1
  funext b
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [localTerm, logGap, logMean, setAverage_eq]
  congr 2
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    by_cases h0 : ringDensity h (x - 0) = 0
    · rw [h0, zero_mul, zero_mul]
    · have h2 := (ringDensity_support hh h0).2
      rw [← dist_eq_norm] at h2
      rw [hin b x (hsub h2)]
  · refine setIntegral_congr_fun (Norms.isOpen_openSquare 0 h).measurableSet fun x hx => ?_
    rw [hin b x (hsub (square_subset_ball _ hh hx))]

/-- The shifted drift, cut off to a bounded open set, is continuous in the shift and the drift. -/
theorem continuous_cut_shift {V : Set Plane} (hV : MeasurableSet V)
    (hVb : Bornology.IsBounded V) :
    Continuous fun q : Plane × Drift => Drift.cut V (Drift.shift q.1 q.2) := by
  refine continuous_iff_seqContinuous.2 fun u q hu => tendsto_of_subseq_tendsto fun ns hns => ?_
  have h0 := hu.comp hns
  obtain ⟨k, -, hlim⟩ := exists_subseq_ae ((continuous_snd.tendsto q).comp h0)
    ((continuous_fst.tendsto q).comp h0) hV hVb
  refine ⟨k, Drift.tendsto_of_ae ?_⟩
  have e : ∀ q : Plane × Drift, ∀ᵐ x, Drift.cut V (Drift.shift q.1 q.2) x =
      V.indicator (fun x => q.2 (x + q.1)) x := fun q => by
    filter_upwards [Drift.cut_ae_eq (Drift.shift q.1 q.2) hV, Drift.shift_ae_eq q.2 q.1]
      with x h1 h2
    rw [h1]
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [ae_restrict_iff' hV] at hlim
  filter_upwards [hlim, e q, ae_all_iff.2 fun n => e (u (ns (k n)))] with x h1 h2 h3
  simp only [Function.comp_apply, h2, h3]
  by_cases hx : x ∈ V
  · simp only [indicator_of_mem hx]
    exact h1 hx
  · simp only [indicator_of_notMem hx, tendsto_const_nhds]

theorem localTerm_cut (hL : Killed.Local.Stmt) (η F h : ℝ) (a : Plane) (b : Drift) :
    localTerm η (Drift.cut (ball a (2 * (F * h))) b) F h a = localTerm η b F h a := by
  refine localTerm_congr hL _ _ ?_
  filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b
    (measurableSet_ball (x := a) (ε := 2 * (F * h)))),
    ae_restrict_mem measurableSet_ball] with x h1 h2
  rw [h1, indicator_of_mem h2]

theorem measurable_localTerm (hA : Killed.Affine.Stmt) (hL : Killed.Local.Stmt)
    (hC : Killed.Continuous.Stmt) {η F h : ℝ} (hF : 1 ≤ F) (hh : 0 < h) :
    Measurable fun q : Plane × Drift => localTerm η q.2 F h q.1 := by
  have h1 := (measurable_localTerm_zero hC (η := η) hF hh).comp
    (continuous_cut_shift (V := ball 0 (2 * (F * h))) measurableSet_ball isBounded_ball).measurable
  have e : (fun q : Plane × Drift => localTerm η q.2 F h q.1) = (fun b : Drift =>
      localTerm η b F h 0) ∘ fun q : Plane × Drift =>
        Drift.cut (ball 0 (2 * (F * h))) (Drift.shift q.1 q.2) := by
    funext q
    rw [Function.comp_apply, localTerm_cut hL, localTerm_shift hA, zero_add]
  rw [e]
  exact h1

theorem measurable_localTerm_right (hA : Killed.Affine.Stmt)
    (hC : Killed.Continuous.Stmt) {η F h : ℝ} (hF : 1 ≤ F) (hh : 0 < h) (a : Plane) :
    Measurable fun b : Drift => localTerm η b F h a := by
  have h1 := (measurable_localTerm_zero hC (η := η) hF hh).comp
    (Drift.continuous_shift a).measurable
  have e : (fun b : Drift => localTerm η b F h a) =
      (fun b : Drift => localTerm η b F h 0) ∘ Drift.shift a := by
    funext b
    rw [Function.comp_apply, localTerm_shift hA, zero_add]
  rw [e]
  exact h1

theorem measurable_sigma_localTerm (hA : Killed.Affine.Stmt) (hL : Killed.Local.Stmt)
    (hC : Killed.Continuous.Stmt) {η F h : ℝ} (hF : 1 ≤ F) (hh : 0 < h) (a : Plane) :
    Measurable[Drift.sigma (ball a (2 * (F * h)))] fun b : Drift => localTerm η b F h a :=
  Drift.measurable_sigma (measurable_localTerm_right hA hC hF hh a)
    fun b => localTerm_cut hL η F h a b

end DensitySup

open DensitySup

/-- `x.s910.Gamma`, the local terms. -/
theorem Density.LocalTerm.proof_of (hA : Killed.Adjoint.Stmt) (hS : Killed.Solves.Stmt)
    (hD : Killed.Data.Stmt) (hF : Killed.Affine.Stmt)
    (hL : Killed.Local.Stmt) (hC : Killed.Continuous.Stmt) : Density.LocalTerm.Stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h a w w' m M hh hw hw' hpos hb
    exact logGap_sub_le hh hw hw' hpos hb
  · intro η F h b a hη hF8 hh hbm hb
    have ht : 0 < F * h := mul_pos (by linarith) hh
    exact ⟨localSol η b (F * h) a,
      localSol_mem hA hS hD Good.Comparison.proof hη.le hbm hb ht a, rfl⟩
  · intro η F h b a z
    exact localTerm_shift hF b F h a z
  · intro η F h hη hF8 hh
    have hF1 : 1 ≤ F := by linarith
    refine ⟨fun a => ?_, measurable_localTerm hF hL hC hF1 hh⟩
    rw [mul_assoc]
    exact measurable_sigma_localTerm hF hL hC hF1 hh a

end PlanarDrift
