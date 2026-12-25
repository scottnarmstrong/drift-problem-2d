module

public import PlanarDrift.Statements.Excess.Mean
public import PlanarDrift.Proofs.Bg.Mean.Exchange
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Excess.Mean.Inputs

/-! `Excess.MeanDual`, §12.4: `⟨(1+r²𝓛)⁻¹f⟩ = ⟨ρf⟩` for stationary `f ≥ 0`.

The exchange of the two variables (`Bg.MeanExchange`) for `H(x,y) = 𝔼[G(x,y) f(y)]`, and
`∫G(x,y)dx = ρ(y)` in the form `Gauge.Duality`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- The density of `resolventLaw`. -/
noncomputable def kern (η r : ℝ) (b : Drift) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ 2)⁻¹ * greenDensity η b (r ^ 2)⁻¹ x y

/-- The sections of a measurable function of a drift and two points. -/
lemma measurable_section {F : Drift → Plane → Plane → ℝ≥0∞}
    (h : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2) (b : Drift) (x : Plane) :
    Measurable fun y => F b x y :=
  h.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
    Measurable fun y : Plane => (b, x, y))

lemma measurable_comp3 {α : Type*} [MeasurableSpace α] {F : Drift → Plane → Plane → ℝ≥0∞}
    (h : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2) {f : α → Drift}
    {g g' : α → Plane} (hf : Measurable f) (hg : Measurable g) (hg' : Measurable g') :
    Measurable fun a => F (f a) (g a) (g' a) :=
  h.comp (hf.prodMk (hg.prodMk hg') : Measurable fun a => (f a, g a, g' a))

lemma measurable_green3 (hM : Model.Measurable.Stmt.{0}) (η : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Measurable fun q : Drift × Plane × Plane => greenDensity η q.1 θ q.2.1 q.2.2 :=
  (hM Drift (fun b => b) η θ Drift.measurable_value (fun b x => Drift.norm_value_le b x)).1 hθ

lemma measurable_kern (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r) :
    Measurable fun q : Drift × Plane × Plane => kern η r q.1 q.2.1 q.2.2 := by
  unfold kern
  exact (measurable_green3 hM η (by positivity : 0 < (r ^ 2)⁻¹)).const_mul _

lemma measurable_kern_fiber (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (x : Plane) : Measurable (kern η r b x) :=
  measurable_section (F := kern η r) (measurable_kern hM hr) b x

lemma resolventLaw_eq_withDensity (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r)
    (b : Drift) (x : Plane) :
    resolventLaw η b r x = volume.withDensity (kern η r b x) := by
  have hm : Measurable (greenDensity η b (r ^ 2)⁻¹ x) :=
    measurable_section (F := fun b x y => greenDensity η (Drift.value b) (r ^ 2)⁻¹ x y)
      (measurable_green3 hM η (by positivity : 0 < (r ^ 2)⁻¹)) b x
  have e : kern η r b x = ENNReal.ofReal (r ^ 2)⁻¹ • greenDensity η b (r ^ 2)⁻¹ x := by
    funext y
    simp only [kern, Pi.smul_apply, smul_eq_mul]
  rw [e, withDensity_smul _ hm, resolventLaw, green]

attribute [local irreducible] kern

lemma lintegral_resolventLaw (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (x : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(resolventLaw η b r x) = ∫⁻ y, kern η r b x y * g y := by
  rw [resolventLaw_eq_withDensity hM hr,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_kern_fiber hM hr b x) hg]
  rfl

/-- The integral of a jointly measurable function over the laws is jointly measurable. -/
lemma measurable_lintegral_law (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r)
    {g : Drift × Plane × Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun q : Drift × Plane =>
      ∫⁻ y, g (q.1, q.2, y) ∂(resolventLaw η q.1 r q.2) := by
  have e : (fun q : Drift × Plane => ∫⁻ y, g (q.1, q.2, y) ∂(resolventLaw η q.1 r q.2)) =
      fun q => ∫⁻ y, kern η r q.1 q.2 y * g (q.1, q.2, y) := by
    funext q
    exact lintegral_resolventLaw hM hr q.1 q.2
      (hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable fun y : Plane => (q.1, q.2, y)))
  rw [e]
  have h1 : Measurable fun s : (Drift × Plane) × Plane => (s.1.1, s.1.2, s.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_prod_right' (f := fun s : (Drift × Plane) × Plane =>
    kern η r s.1.1 s.1.2 s.2 * g (s.1.1, s.1.2, s.2))
    ((measurable_comp3 (F := kern η r) (measurable_kern hM hr)
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd).mul (hg.comp h1))

/-- A shift of the drift shifts the resolvent. -/
lemma greenDensity_shift (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (z x y : Plane) :
    greenDensity η b (r ^ 2)⁻¹ (x + z) (y + z) =
      greenDensity η (Drift.shift z b) (r ^ 2)⁻¹ x y := by
  have haff := (hA η r 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z hr
    one_pos (Drift.measurable_coe b) (Drift.norm_value_le b)
    (by funext y; simp [LinearIsometryEquiv.eq_symm_apply])).1 (r ^ 2)⁻¹ x y (by positivity)
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, one_pow] at haff
  have hc : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    refine (Drift.shift_ae_eq b z).trans (ae_of_all _ fun y => ?_)
    simp only [add_comm y z]
  rw [greenDensity_congr hc, add_comm x z, add_comm y z, haff]

/-! ### The function `H(x,y) = 𝔼[G(x,y) f(y)]` -/

section Exchange

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {F : Drift → Plane → Plane → ℝ≥0∞}

lemma measurable_mean (hF : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2) :
    Measurable fun q : Plane × Plane => ∫⁻ b, F b q.1 q.2 ∂μ :=
  Measurable.lintegral_prod_left' (f := fun s : Drift × Plane × Plane => F s.1 s.2.1 s.2.2) hF

/-- `∫⁻_{x ∈ A} ∫⁻ y` of the mean is the mean of the iterated integral. -/
lemma lintegral_mean_swap
    (hF : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2) (A : Set Plane) :
    ∫⁻ x in A, ∫⁻ y, (∫⁻ b, F b x y ∂μ) = ∫⁻ b, (∫⁻ x in A, ∫⁻ y, F b x y) ∂μ := by
  have h1 : ∀ x : Plane, ∫⁻ y, (∫⁻ b, F b x y ∂μ) = ∫⁻ b, (∫⁻ y, F b x y) ∂μ := fun x =>
    (lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure Plane)) (f := fun b y => F b x y)
      (measurable_comp3 hF measurable_fst measurable_const measurable_snd).aemeasurable).symm
  simp only [h1]
  have h2 : Measurable fun s : Drift × Plane => ∫⁻ y, F s.1 s.2 y := by
    exact Measurable.lintegral_prod_right'
      (f := fun t : (Drift × Plane) × Plane => F t.1.1 t.1.2 t.2)
      (measurable_comp3 hF (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd)
  exact lintegral_lintegral_swap (μ := volume.restrict A) (ν := μ)
    (f := fun x b => ∫⁻ y, F b x y) (h2.comp (measurable_snd.prodMk measurable_fst)).aemeasurable

/-- The same with the roles of the two points exchanged. -/
lemma lintegral_mean_swap'
    (hF : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2) (A : Set Plane) :
    ∫⁻ y in A, ∫⁻ x, (∫⁻ b, F b x y ∂μ) = ∫⁻ b, (∫⁻ y in A, ∫⁻ x, F b x y) ∂μ :=
  lintegral_mean_swap (F := fun b y x => F b x y)
    (measurable_comp3 hF measurable_fst (measurable_snd.comp measurable_snd)
      (measurable_fst.comp measurable_snd)) A

omit [IsProbabilityMeasure μ] in
lemma mean_periodic (hF : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2)
    {T : Drift → Drift} (hT : Measurable T) (hμ : μ.map T = μ) (z : Plane)
    (h : ∀ᵐ y : Plane, ∀ᵐ b ∂μ, ∀ x, F (T b) x y = F b (x + z) (y + z)) :
    ∀ᵐ q ∂(volume.prod volume : Measure (Plane × Plane)),
      ∫⁻ b, F b (q.1 + z) (q.2 + z) ∂μ = ∫⁻ b, F b q.1 q.2 ∂μ := by
  have h' : ∀ᵐ q ∂(volume.prod volume : Measure (Plane × Plane)),
      ∀ᵐ b ∂μ, ∀ x, F (T b) x q.2 = F b (x + z) (q.2 + z) :=
    Measure.quasiMeasurePreserving_snd.ae h
  refine h'.mono fun q hq => ?_
  have h1 : ∫⁻ b, F b (q.1 + z) (q.2 + z) ∂μ = ∫⁻ b, F (T b) q.1 q.2 ∂μ :=
    lintegral_congr_ae (hq.mono fun b hb => (hb q.1).symm)
  have hb : Measurable fun b => F b q.1 q.2 :=
    measurable_comp3 hF measurable_id measurable_const measurable_const
  have h2 := lintegral_map (μ := μ) hb hT
  rw [hμ] at h2
  rw [h1, ← h2]

end Exchange

end ExcMean

open ExcMean

theorem Excess.MeanDual.proof : Excess.MeanDual.Stmt := by
  have hM : Model.Measurable.Stmt.{0} :=
    measurable_kernels
  have hA : Resolvent.Affine.Stmt :=
    Resolvent.Affine.proof
  have hD : Gauge.Duality.Stmt :=
    Gauge.Duality.proof
  intro μ _ Q hQ η r hη hr f hf hst
  have hmk : Measurable fun q : Drift × Plane × Plane => kern η r q.1 q.2.1 q.2.2 :=
    measurable_kern hM hr
  have hfm : ∀ b, Measurable (f b) := fun b => hf.comp measurable_prodMk_left
  set F : Drift → Plane → Plane → ℝ≥0∞ := fun b x y => kern η r b x y * f b y with hFd
  have hF : Measurable fun q : Drift × Plane × Plane => F q.1 q.2.1 q.2.2 :=
    hmk.mul (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hper : ∀ k : Fin 2 → ℤ, ∀ᵐ q ∂(volume.prod volume : Measure (Plane × Plane)),
      ∫⁻ b, F b (q.1 + latticePoint k) (q.2 + latticePoint k) ∂μ = ∫⁻ b, F b q.1 q.2 ∂μ := by
    intro k
    have hsm : Measurable (Drift.shift (latticePoint k)) :=
      (Drift.continuous_shift _).measurable
    refine mean_periodic hF hsm (hQ.stationary k) _ ?_
    have hae : ∀ᵐ y : Plane, ∀ᵐ b ∂μ,
        f (Drift.shift (latticePoint k) b) y = f b (y + latticePoint k) := by
      have hset : MeasurableSet {s : Drift × Plane |
          f (Drift.shift (latticePoint k) s.1) s.2 = f s.1 (s.2 + latticePoint k)} :=
        measurableSet_eq_fun
          (hf.comp ((hsm.comp measurable_fst).prodMk measurable_snd))
          (hf.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
      exact (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure Plane))
        (p := fun b y => f (Drift.shift (latticePoint k) b) y = f b (y + latticePoint k))
        hset).1 (ae_of_all _ fun b => hst b k)
    refine hae.mono fun y hy => hy.mono fun b hb x => ?_
    simp only [hFd, kern, greenDensity_shift hA hr, hb]
  have hex := Bg.MeanExchange.proof (fun q => ∫⁻ b, F b q.1 q.2 ∂μ) (measurable_mean hF) hper
  have hL : ∫⁻ x in unitCell, ∫⁻ y, (∫⁻ b, F b x y ∂μ) =
      ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, f b y ∂(resolventLaw η b r x)) ∂μ := by
    rw [lintegral_mean_swap hF]
    refine lintegral_congr fun b => lintegral_congr fun x => ?_
    rw [lintegral_resolventLaw hM hr b x (hfm b)]
  have hR : ∫⁻ y in unitCell, ∫⁻ x, (∫⁻ b, F b x y ∂μ) =
      ∫⁻ b : Drift, (∫⁻ x in unitCell, ENNReal.ofReal (density η b r x) * f b x) ∂μ := by
    rw [lintegral_mean_swap' hF]
    refine lintegral_congr fun b => ?_
    set f' : Plane → ℝ≥0∞ := unitCell.indicator (f b) with hf'
    have hf'm : Measurable f' := (hfm b).indicator BgMean.measurableSet_unitCell
    have hdual := (hD η r b hη.le hr (Drift.measurable_coe b) (Drift.norm_value_le b)).1 f' hf'm
    have hkm : Measurable fun s : Plane × Plane => kern η r b s.1 s.2 * f' s.2 :=
      (measurable_comp3 (F := kern η r) hmk measurable_const measurable_fst measurable_snd).mul
        (hf'm.comp measurable_snd)
    have e1 : ∫⁻ y in unitCell, ∫⁻ x, F b x y = ∫⁻ y, ∫⁻ x, kern η r b x y * f' y := by
      rw [← lintegral_indicator BgMean.measurableSet_unitCell]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ unitCell
      · simp only [indicator_of_mem hy, hf', hFd]
      · simp only [indicator_of_notMem hy, hf', mul_zero, lintegral_zero]
    have e2 : ∫⁻ y, ENNReal.ofReal (density η b r y) * f' y =
        ∫⁻ x in unitCell, ENNReal.ofReal (density η b r x) * f b x := by
      rw [← lintegral_indicator BgMean.measurableSet_unitCell]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ unitCell
      · simp only [indicator_of_mem hy, hf']
      · simp only [indicator_of_notMem hy, hf', mul_zero]
    rw [e1, lintegral_lintegral_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane)) (f := fun y x => kern η r b x y * f' y)
      (hkm.comp (measurable_snd.prodMk measurable_fst)).aemeasurable, ← e2, ← hdual]
    refine lintegral_congr fun x => ?_
    rw [lintegral_resolventLaw hM hr b x hf'm]
  rw [← hL, hex, hR]

end PlanarDrift
