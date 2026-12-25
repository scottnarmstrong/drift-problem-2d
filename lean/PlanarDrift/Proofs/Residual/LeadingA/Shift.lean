module

public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Residual.LeadingA.Field
public import PlanarDrift.Proofs.Closing.Model1

/-! `Residual.LocalShift`, §11.4: the local residual of `□_z` is that of `□_0` for the
shifted drift, almost surely. The gauge and the event `𝒢` are equivariant under shifts for every
drift; the local residual is a version of a conditional expectation, and a conditional expectation
is equivariant under a measure preserving map. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace LeadingLocal

/-! ### The gauge of a shifted drift -/

/-- The gauge of the shifted drift is the shifted gauge. -/
lemma gauge_shift (hA : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (x : Plane)
    (b : Drift) :
    density η (Drift.shift x b) r = rescale x 1 (density η b r) ∧
    residual η (Drift.shift x b) r = rescale x 1 (residual η b r) ∧
    stream η (Drift.shift x b) r = rescale x 1 (stream η b r) := by
  have h := fun y => hA η r 1 1 b _ (LinearIsometryEquiv.refl ℝ Plane) x hη hr one_pos
    b.measurable_coe b.norm_value_le rfl (fun p => by simp) y
  have e : (Drift.shift x b : Plane → Plane) =ᵐ[volume]
      fun y => (LinearIsometryEquiv.refl ℝ Plane).symm
        (b (x + (1 : ℝ) • (LinearIsometryEquiv.refl ℝ Plane) y)) := by
    filter_upwards [Drift.shift_ae_eq (b := b) x] with y hy
    rw [hy, one_smul, add_comm]
    rfl
  rw [density_congr e, residual_congr e, stream_congr e]
  simp only [one_mul, div_one, one_smul] at h ⊢
  refine ⟨funext fun y => (h y).1.trans ?_, funext fun y => (h y).2.1.trans ?_,
    funext fun y => (h y).2.2.trans ?_⟩
  · simp [rescale]
  · simp only [rescale, one_smul]; rfl
  · simp [rescale]

section Units

variable {E : Type*} [NormedAddCommGroup E] {l : ℝ}

private lemma holderNorm_rescale (hl : 0 < l) (α : ℝ) (x : Plane) (f : Plane → E) :
    holderNorm α 0 l (rescale x 1 f) = holderNorm α x l f := by
  rw [Norms.holderNorm_eq hl, Norms.holderNorm_eq hl (z := x)]
  simp [rescale]

private lemma avgNorm_rescale (hl : 0 < l) (p : ℝ≥0∞) (x : Plane) (f : Plane → E) :
    avgNorm p 0 l (rescale x 1 f) = avgNorm p x l f := by
  rw [Norms.avgNorm_eq hl, Norms.avgNorm_eq hl (z := x)]
  simp [rescale]

end Units

/-- `𝒢(□)` for the square with centre `x` and the drift `b` is `𝒢` for the square with centre `0`
and the shifted drift. -/
lemma isGoodHalo_shift (hA : Gauge.Affine.Stmt) (hCG : CG.Affine.Stmt) {μ : Measure Drift}
    {Q η P δ s : ℝ} {N : ℕ} (hη : 0 ≤ η) (hs : 0 < s) (hN : 0 < N) (x : Plane) (b : Drift) :
    IsGoodHalo μ Q η P N δ s 0 (Drift.shift x b) ↔ IsGoodHalo μ Q η P N δ s x b := by
  obtain ⟨e1, e2, e3⟩ := gauge_shift hA hη hs x b
  have hl : 0 < N * s := by positivity
  have e4 : (fun y => (rescale x 1 (density η b s) y)⁻¹) =
      rescale x 1 fun y => (density η b s y)⁻¹ := rfl
  have e5 : ∀ K : Fin 2 → Fin N, gaugeExcess μ η s (subCentre 0 (N * s) N K) s (Drift.shift x b) =
      gaugeExcess μ η s (subCentre x (N * s) N K) s b := fun K => by
    have h := (hCG x (subCentre 0 (N * s) N K) 1 s (runningDiffusivity μ η s) (density η b s)
      (stream η b s) one_pos hs).2.2
    have e : x + (1 : ℝ) • subCentre 0 (N * s) N K = subCentre x (N * s) N K := by
      ext i
      simp [subCentre]
      ring
    rw [one_mul, e] at h
    rw [gaugeExcess, gaugeExcess, e1, e3, h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun K => ?_, ?_⟩
    · rwa [e2, holderNorm_rescale hl] at h1
    · rw [← e5]; exact h2 K
    · rwa [e1, e4, avgNorm_rescale hl, avgNorm_rescale hl] at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun K => ?_, ?_⟩
    · rwa [e2, holderNorm_rescale hl]
    · rw [e5]; exact h2 K
    · rwa [e1, e4, avgNorm_rescale hl, avgNorm_rescale hl]

/-! ### Shifts and the information in a set -/

lemma shift_shift (x y : Plane) (b : Drift) :
    Drift.shift x (Drift.shift y b) = Drift.shift (x + y) b := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.shift y b) x, Drift.shift_ae_eq b (x + y),
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae (Drift.shift_ae_eq b y)]
    with u h1 h2 h3
  rw [h1, h2, h3, add_assoc]

lemma shift_cut {U V : Set Plane} (hU : MeasurableSet U) (hV : MeasurableSet V) (x : Plane)
    (h : ∀ u, u + x ∈ U ↔ u ∈ V) (b : Drift) :
    Drift.shift x (Drift.cut U b) = Drift.cut V (Drift.shift x b) := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.cut U b) x, Drift.cut_ae_eq (Drift.shift x b) hV,
    Drift.shift_ae_eq b x,
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae (Drift.cut_ae_eq b hU)]
    with u h1 h2 h3 h4
  rw [h1, h2, h4]
  by_cases hu : u ∈ V
  · rw [indicator_of_mem hu, indicator_of_mem ((h u).2 hu), h3]
  · rw [indicator_of_notMem hu, indicator_of_notMem fun h' => hu ((h u).1 h')]

lemma sigma_shift {U V : Set Plane} (hU : MeasurableSet U) (hV : MeasurableSet V) (x : Plane)
    (h : ∀ u, u + x ∈ U ↔ u ∈ V) :
    Drift.sigma U = (Drift.sigma V).comap (Drift.shift x) := by
  have h0 : Drift.shift (0 : Plane) = id := funext fun b => Drift.ext_ae
    ((Drift.shift_ae_eq b 0).trans (.of_forall fun u => by simp))
  have h1 : (borel Drift).comap (Drift.shift x) = borel Drift := by
    refine le_antisymm (Drift.continuous_shift x).measurable.comap_le fun s hs => ?_
    refine ⟨Drift.shift (-x) ⁻¹' s, (Drift.continuous_shift (-x)).measurable hs, ?_⟩
    rw [← preimage_comp]
    have : Drift.shift (-x) ∘ Drift.shift x = id := by
      funext b
      rw [Function.comp_apply, shift_shift, neg_add_cancel, h0]
    rw [this, preimage_id]
  have h2 : Drift.shift x ∘ Drift.cut U = Drift.cut V ∘ Drift.shift x :=
    funext fun b => shift_cut hU hV x h b
  change (borel Drift).comap (Drift.cut U) =
    ((borel Drift).comap (Drift.cut V)).comap (Drift.shift x)
  rw [MeasurableSpace.comap_comp, ← h2, ← MeasurableSpace.comap_comp, h1]

/-- The conditional expectation of `f ∘ T` for a measure preserving map `T`. -/
lemma condExp_comp_ae_eq {Ω Ω' : Type*} {m0 : MeasurableSpace Ω}
    {m m0' : MeasurableSpace Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : Ω → Ω'}
    (hT : MeasurePreserving T μ ν) (hm : m ≤ m0') {f : Ω' → ℝ}
    (hf : Integrable f ν) : μ[f ∘ T | m.comap T] =ᵐ[μ] ν[f | m] ∘ T := by
  have hm' : m.comap T ≤ m0 :=
    (MeasurableSpace.comap_mono hm).trans hT.measurable.comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' (hT.integrable_comp_of_integrable hf)
    (fun s _ _ => (hT.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩ -
    have ht' := hm _ ht
    have h1 : ∀ g : Ω' → ℝ, AEStronglyMeasurable g ν →
        ∫ x in T ⁻¹' t, (g ∘ T) x ∂μ = ∫ y in t, g y ∂ν := fun g hg => by
      have h2 := hT.restrict_preimage ht'
      rw [← h2.map_eq, integral_map h2.measurable.aemeasurable]
      · rfl
      · rw [h2.map_eq]; exact hg.restrict
    rw [h1 _ integrable_condExp.aestronglyMeasurable, h1 _ hf.aestronglyMeasurable,
      setIntegral_condExp hm hf ht]
  · exact (stronglyMeasurable_condExp.comp_measurable
      (comap_measurable T)).aestronglyMeasurable

variable {S : Scales}

/-- `r₀ z ∈ ℤ²`: here it matters that `r₀` is an integer. -/
lemma measurePreserving_shift {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) (S : Scales)
    (z : Fin 2 → ℤ) : MeasurePreserving (Drift.shift (S.r₀ • latticePoint z)) μ μ := by
  have e : S.r₀ • latticePoint z =
      latticePoint fun i => (⌊S.g ^ (1 / 10 : ℝ) * S.r⌋₊ : ℤ) * z i := by
    ext i
    simp [latticePoint, Scales.r₀]
  refine ⟨(Drift.continuous_shift _).measurable, ?_⟩
  rw [e]
  exact hμ.stationary _

lemma trueField_shift (hA : Gauge.Affine.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) (w : Plane)
    (b : Drift) (y : Plane) :
    S.trueField (Drift.shift (S.r₀ • w) b) y = S.trueField b (y + w) := by
  rw [trueField_apply, trueField_apply, (gauge_shift hA hη.le hr _ b).2.1, rescale, one_smul,
    smul_add, add_comm]

/-- The integrals of `ẽ` for the shifted drift, for every drift. -/
lemma trueInt_shift (hA : Gauge.Affine.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀) (w : Plane)
    (ψ : Plane → Plane) (b : Drift) :
    S.trueInt (fun y => ψ (y + w)) (Drift.shift (S.r₀ • w) b) = S.trueInt ψ b := by
  simp only [Scales.trueInt, trueField_shift hA hη hr, op_translate]
  exact integral_add_right_eq_self (μ := volume)
    (fun y => ⟪S.trueField b y, resolventOp S.σ ψ y⟫) w

lemma mem_good_shift (hA : Gauge.Affine.Stmt) (hCG : CG.Affine.Stmt) (hη : 0 < S.η)
    (hr : 0 < S.r₀) (hN : 4 ≤ S.N) (z : Fin 2 → ℤ) (b : Drift) :
    Drift.shift (S.r₀ • latticePoint z) b ∈ S.good 0 ↔ b ∈ S.good z := by
  have e : S.r₀ • latticePoint 0 = 0 := by ext i; simp [latticePoint]
  have h := isGoodHalo_shift hA hCG (μ := S.μ) (Q := S.Q) (P := S.P) (δ := S.δ) hη.le hr
    (by lia : 0 < S.N) (S.r₀ • latticePoint z) b
  simpa only [Scales.good, goodHalo, mem_ofPred_eq, e] using h

lemma mem_haloAt_shift (z : Fin 2 → ℤ) (u : Plane) :
    u + S.r₀ • latticePoint z ∈ S.haloAt z ↔ u ∈ S.haloAt 0 := by
  simp [Scales.haloAt, halo, openSquare, latticePoint]

end LeadingLocal

open LeadingLocal

theorem Residual.LocalShift.proof_of (hC : Model.Continuous.Stmt)
    (hG : Residual.GoodMeasurable.Stmt) (hL : Residual.LocalMean.Stmt) :
    Residual.LocalShift.Stmt := by
  have hA := Gauge.Affine.proof
  have hCG := CG.Affine.proof
  intro S hμ hη hr hN hδ z ψ B hψ
  have hGm : ∀ z, MeasurableSet (S.good z) := fun z =>
    (hG S.μ S.Q S.η S.P S.δ S.r₀ S.N _ hη hr).1
  have hT := measurePreserving_shift hμ S z
  set T := Drift.shift (S.r₀ • latticePoint z)
  have hψ0 : IsCkTest 2 1 (openSquare (latticePoint 0) 4) B fun y => ψ (y + latticePoint z) :=
    isCkTest_translate (by
      have e : latticePoint 0 + latticePoint z = latticePoint z := by ext i; simp [latticePoint]
      rwa [e])
  set ψ₀ : Plane → Plane := fun y => ψ (y + latticePoint z)
  obtain ⟨C, -, hCb⟩ := exists_abs_trueInt_le hC |S.σ - 1|
  have hint : ∀ (z : Fin 2 → ℤ) (ψ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      IntegrableOn (S.trueInt ψ) (S.good z) S.μ := fun z ψ B h =>
    Integrable.of_bound (measurable_trueInt hC hη hr h.contDiff).aestronglyMeasurable
      (C * S.δ * B) ((ae_restrict_mem (hGm z)).mono fun b hb =>
        hCb S z hη hr hN hδ le_rfl ψ B h b hb)
  have key : ∀ (z : Fin 2 → ℤ) (ψ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      S.localInt z ψ =ᵐ[S.μ]
        S.μ[(S.good z).indicator (S.trueInt ψ) | Drift.sigma (S.haloAt z)] := fun z ψ B h => by
    obtain ⟨-, -, -, h4, -⟩ := hL ℝ S.μ (S.haloAt z) (S.good z) (measurableSet_haloAt S z) (hGm z)
    exact (Filter.EventuallyEq.of_eq (funext (localInt_eq hC hη hr hN hδ (hGm z) h))).trans
      (h4 _ (measurable_trueInt hC hη hr h.contDiff) (hint z ψ B h)).2.1
  have e1 : (S.good z).indicator (S.trueInt ψ) =
      (S.good 0).indicator (S.trueInt ψ₀) ∘ T := by
    funext b
    have h1 := mem_good_shift hA hCG hη hr hN z b
    have h2 := trueInt_shift hA hη hr (latticePoint z) ψ b
    by_cases hb : b ∈ S.good z
    · rw [Function.comp_apply, indicator_of_mem hb, indicator_of_mem (h1.2 hb), ← h2]
    · rw [Function.comp_apply, indicator_of_notMem hb, indicator_of_notMem fun h => hb (h1.1 h)]
  have e2 : Drift.sigma (S.haloAt z) = (Drift.sigma (S.haloAt 0)).comap T :=
    sigma_shift (measurableSet_haloAt S z) (measurableSet_haloAt S 0)
      (S.r₀ • latticePoint z) (mem_haloAt_shift z)
  have h3 := condExp_comp_ae_eq hT (Drift.sigma_le (measurableSet_haloAt S 0))
    ((integrable_indicator_iff (hGm 0)).2 (hint 0 ψ₀ B hψ0))
  rw [← e1, ← e2] at h3
  filter_upwards [key z ψ B hψ, h3, hT.quasiMeasurePreserving.ae (key 0 ψ₀ B hψ0)] with b h4 h5 h6
  exact ⟨by rw [h4, h5, Function.comp_apply, h6], (trueInt_shift hA hη hr _ ψ b).symm⟩

end PlanarDrift
