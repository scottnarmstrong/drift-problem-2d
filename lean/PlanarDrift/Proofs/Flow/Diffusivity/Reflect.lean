module

public import PlanarDrift.Proofs.Flow.Diffusivity.Level
public import PlanarDrift.Proofs.Flow.Diffusivity.Chains
public import PlanarDrift.Proofs.Flow.Bonds.Reflect
public import PlanarDrift.Proofs.Flow.Space.Basic

/-! For `Flow.FourSecond.Stmt`: the reflection `x ↦ -x` (P3) acts on data and sources, and it
commutes with the mean correction, the bonds and the operator of a pair of corrections, up to the
change of the sign of the positions (§7.3, §7.6). So the source `𝖬 x̂_i` is odd. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowBonds (ae_neg neg_mem_square outerPart_eq_zero_iff)
open PlanarDrift.FlowSpace (source_fn_ae)

namespace PlanarDrift.FlowDiff

/-- The reflection of the plane. -/
@[expose] noncomputable def refl : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ

theorem refl_apply (x : Plane) : refl x = -x := rfl

theorem isSquareSymm_refl : IsSquareSymm refl := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact neg_mem_square.2 hy
  · exact fun hx => ⟨-x, neg_mem_square.2 hx, by simp [refl_apply]⟩

/-- The reflections of data and of sources. -/
structure Refl {ℓ : ℕ} (Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (Ss : SourceSpace →L[ℝ] SourceSpace) :
    Prop where
  data : ∀ w, (Sd w).fn =ᵐ[volume] fun x => w.fn (-x)
  source : ∀ u, (Ss u).fn =ᵐ[volume] fun x => u.fn (-x)

theorem ae_squareMeasure_iff {l : ℝ} {P : Plane → Prop} :
    (∀ᵐ x ∂squareMeasure 0 l, P x) ↔ ∀ᵐ x ∂volume.restrict (openSquare 0 l), P x := by
  rw [squareMeasure]
  exact Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.2 (LocalSpace.volume_square_ne_top 0 l))

theorem exists_refl (H : Flow.SpaceMaps.Stmt) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ (Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (Ss : SourceSpace →L[ℝ] SourceSpace),
      Refl Sd Ss := by
  obtain ⟨C, hC⟩ := H
  obtain ⟨Sd, -, hd⟩ := (hC ℓ hℓ).2.2.2 refl isSquareSymm_refl
  have h3 := (hC 3 le_rfl).2.2.2 refl isSquareSymm_refl
  simp only [Nat.cast_ofNat] at h3
  obtain ⟨S, -, hS⟩ := h3
  have hm (u : SourceSpace) : outerPart (S (SourceSpace.incl u)) = 0 := by
    rw [outerPart_eq_zero_iff]
    filter_upwards [hS (SourceSpace.incl u),
      ae_neg ((outerPart_eq_zero_iff _).1 u.2)] with x h1 h2 h
    rw [h1]
    exact h2 fun h3 => h (neg_mem_square.1 h3)
  let Ss : SourceSpace →L[ℝ] SourceSpace :=
    (S.comp SourceSpace.incl).codRestrict outerPart.toLinearMap.ker hm
  refine ⟨Sd, Ss, fun w => hd w, fun u => ?_⟩
  refine (source_fn_ae _).trans ((hS (SourceSpace.incl u)).trans ?_)
  exact (ae_neg (source_fn_ae u)).mono fun x hx => hx.symm

/-! ### Linearity of the function of a datum -/

theorem fn_smul_ae {l : ℝ} (c : ℝ) (w : LocalSpace l) :
    (c • w).fn =ᵐ[volume.restrict (openSquare 0 l)] fun x => c * w.fn x := by
  have h1 : LocalSpace.toLp l (c • w) =ᵐ[squareMeasure 0 l] c • LocalSpace.toLp l w := by
    rw [map_smul]; exact Lp.coeFn_smul _ _
  have h2 := ae_squareMeasure_iff.1 h1
  filter_upwards [h2, ae_restrict_mem (NormsGrid.measurableSet_openSquare 0 l)] with x hx hxl
  simpa [LocalSpace.fn, hxl] using hx

theorem isOdd_of_neg {ℓ : ℕ} {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ}
    {Ss : SourceSpace →L[ℝ] SourceSpace} (h : Refl Sd Ss) {u : SourceSpace} (hu : Ss u = -u) :
    u.IsOdd := by
  have h1 : (-u).fn =ᵐ[volume] fun x => -u.fn x := by
    have h2 : SourceSpace.incl (-u) = (-1 : ℝ) • SourceSpace.incl u := by simp
    have h3 := (ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 3)).1
      (fn_smul_ae (-1) (SourceSpace.incl u))
    filter_upwards [source_fn_ae (-u), source_fn_ae u, h3] with x a1 a2 a3
    rw [a1, a2, h2]
    by_cases hx : x ∈ openSquare 0 3
    · rw [a3 hx]; ring
    · simp [LocalSpace.fn, hx]
  have h4 := h.source u
  rw [hu] at h4
  filter_upwards [h1, h4] with x a1 a2
  rw [← a2, a1]

theorem refl_coord (H : Flow.SpaceBasic.Stmt) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace} (h : Refl Sd Ss)
    (i : Fin 2) : Sd (LocalSpace.coord ℓ i) = -LocalSpace.coord ℓ i := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  obtain ⟨h1, h2, -⟩ := H.1 ℓ hl
  have h3 : (LocalSpace.coord ℓ i).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x => x i := h2 _ _ _
  have h4 := ae_neg ((ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 ℓ)).1 h3)
  refine h1 _ _ ?_
  rw [← neg_one_smul ℝ (LocalSpace.coord ℓ i)]
  filter_upwards [ae_restrict_of_ae (h.data (LocalSpace.coord ℓ i)), h3, ae_restrict_of_ae h4,
    fn_smul_ae (-1) (LocalSpace.coord ℓ i), ae_restrict_mem
        (NormsGrid.measurableSet_openSquare 0 ℓ)]
    with x a1 a2 a3 a4 hx
  rw [a1, a4, a2, a3 (neg_mem_square.2 hx)]
  simp

section

variable {ℓ : ℕ} {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}

theorem comp_refl (H : Flow.SpaceBasic.Stmt) (h : Refl Sd Ss) {T T' : Oper ℓ}
    (hT : CommutesWith refl T T') : T'.comp Sd = Ss.comp T := by
  ext f
  exact H.2 _ _ ((hT f (Sd f) (h.data f)).trans (h.source (T f)).symm)

/-! ### Bonds -/

/-- The free bond is invariant under the reflection. -/
theorem freeBond_refl (H : Flow.SpaceBasic.Stmt) (h : Refl Sd Ss) (hℓ : 3 ≤ ℓ) {σ K : ℝ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hR : IsFreeBond σ K ℓ R)
    (x : Fin 2 → ℤ) : (R x).comp Ss = Sd.comp (R (-x)) := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  ext u
  refine (H.1 ℓ hl).1 _ _ ?_
  have h1 := ae_neg ((ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 ℓ)).1 (hR (-x) u))
  have h2 := (measurePreserving_add_right volume (latticePoint x)).quasiMeasurePreserving.ae
    (h.source u)
  have h3 (c : Plane) : ∫ y', σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (c - y') * (Ss u).fn y' =
      ∫ y', σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (-c - y') * u.fn y' := by
    rw [← integral_neg_eq_self (fun y' => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (-c - y') * u.fn y')]
    refine integral_congr_ae ?_
    filter_upwards [h.source u] with y hy
    rw [hy, show -c - -y = -(c - y) by abel]
    simp only [yukawa, heat, norm_neg]
  filter_upwards [hR x (Ss u), ae_restrict_of_ae h1, ae_restrict_of_ae h2,
    ae_restrict_of_ae (h.data (R (-x) u)), ae_restrict_mem (NormsGrid.measurableSet_openSquare 0 ℓ)]
    with y a1 a2 a3 a4 hy
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a1, a4,
    a2 (neg_mem_square.2 hy), a3, h3, FlowBonds.latticePoint_neg, neg_add]

theorem tsum_comp {ι E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ι → E →L[ℝ] F} (hf : Summable f) (S : E' →L[ℝ] E) :
    (∑' i, f i).comp S = ∑' i, (f i).comp S :=
  ((ContinuousLinearMap.compL ℝ E' E F).flip S).map_tsum hf

theorem comp_tsum {ι E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : ι → E →L[ℝ] F} (hf : Summable f) (S : F →L[ℝ] F') :
    S.comp (∑' i, f i) = ∑' i, S.comp (f i) :=
  (ContinuousLinearMap.compL ℝ E F F' S).map_tsum hf

/-- The mean bond is invariant under the reflection. -/
theorem meanBond_refl {γ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}
    (hR : ∀ x, (R x).comp Ss = Sd.comp (R (-x))) (hT : T.comp Sd = Ss.comp T)
    (h1 : ∀ m x, Summable fun y => ((R (x - y)).comp T).comp (bornBond γ R T m y))
    (h2 : ∀ x, Summable fun m => bornBond γ R T m x) (x : Fin 2 → ℤ) :
    (meanBond γ R T x).comp Ss = Sd.comp (meanBond γ R T (-x)) := by
  have key : ∀ m x, (bornBond γ R T m x).comp Ss = Sd.comp (bornBond γ R T m (-x)) := by
    intro m
    induction m with
    | zero => exact hR
    | succ m ih =>
      intro x
      simp only [bornBond]
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, tsum_comp (h1 m x),
        comp_tsum (h1 m (-x)), ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
      congr 1
      refine tsum_congr fun y => ?_
      rw [Equiv.neg_apply, ContinuousLinearMap.comp_assoc, ih, neg_neg,
        ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc (R _) T Sd, hT,
        ← ContinuousLinearMap.comp_assoc, hR, show -(x - -y) = -x - y by abel]
      simp only [ContinuousLinearMap.comp_assoc]
  rw [meanBond, meanBond, tsum_comp (h2 x), comp_tsum (h2 (-x))]
  exact tsum_congr fun m => key m x

/-- The function `x̂_i` is odd. -/
theorem linearHat_refl {K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}
    (hR : ∀ x, (Rm x).comp Ss = Sd.comp (Rm (-x))) (hT : T.comp Sd = Ss.comp T) {i : Fin 2}
    (hc : Sd (LocalSpace.coord ℓ i) = -LocalSpace.coord ℓ i)
    (hs : ∀ u, Summable fun x => Rm x u) : Sd (linearHat K Rm T i) = -linearHat K Rm T i := by
  have h1 : Ss (T (LocalSpace.coord ℓ i)) = -T (LocalSpace.coord ℓ i) := by
    have := congrArg (fun S : Oper ℓ => S (LocalSpace.coord ℓ i)) hT
    simp only [ContinuousLinearMap.comp_apply, hc, map_neg] at this
    exact this.symm
  have h2 : Summable fun z => Rm (-z) (T (LocalSpace.coord ℓ i)) :=
    (hs (T (LocalSpace.coord ℓ i))).comp_injective (Equiv.neg (Fin 2 → ℤ)).injective
  have h3 : Sd (∑' z, Rm (-z) (T (LocalSpace.coord ℓ i))) =
      -∑' z, Rm (-z) (T (LocalSpace.coord ℓ i)) := by
    rw [Sd.map_tsum h2, ← tsum_neg, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    have := congrArg (fun S : SourceSpace →L[ℝ] LocalSpace ℓ => S (T (LocalSpace.coord ℓ i)))
      (hR (-z))
    simp only [ContinuousLinearMap.comp_apply, h1, map_neg, neg_neg] at this
    rw [Equiv.neg_apply, neg_neg, ← this]
  rw [linearHat, map_add, map_smul, h3, hc]
  module

/-! ### A pair of corrections -/

theorem integral_comp_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Oper ℓ}
    (h : Integrable S P) (W : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) :
    (∫ ω, S ω ∂P).comp W = ∫ ω, (S ω).comp W ∂P :=
  (((ContinuousLinearMap.compL ℝ (LocalSpace ℓ) (LocalSpace ℓ) SourceSpace).flip
    W).integral_comp_comm h).symm

theorem integral_comp_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Oper ℓ}
    (h : Integrable S P) (V : SourceSpace →L[ℝ] SourceSpace) :
    V.comp (∫ ω, S ω ∂P) = ∫ ω, V.comp (S ω) ∂P :=
  ((ContinuousLinearMap.compL ℝ (LocalSpace ℓ) SourceSpace SourceSpace V).integral_comp_comm h).symm

theorem shift_conj (z : Fin 2 → ℤ) (b : Drift) : Drift.shift (latticePoint z) (Drift.conj refl b) =
    Drift.conj refl (Drift.shift (latticePoint (-z)) b) := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.conj refl b) (latticePoint z),
    (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae
      (Drift.conj_ae_eq (b := b) refl),
      Drift.conj_ae_eq (b := Drift.shift (latticePoint (-z)) b) refl,
    ae_neg (Drift.shift_ae_eq b (latticePoint (-z)))] with x h1 h2 h3 h4
  rw [h1, h2, h3, refl_apply, refl_apply, h4, FlowBonds.latticePoint_neg, neg_add]

theorem centred_refl (H : Flow.SpaceBasic.Stmt) (h : Refl Sd Ss) {μ : Measure Drift} {A : ℝ}
    {D : Drift → Oper ℓ} (hD : IsCorrection ℓ A D)
    (hT : (∫ d, D d ∂μ).comp Sd = Ss.comp (∫ d, D d ∂μ)) (b : Drift) (z : Fin 2 → ℤ) :
    (centredAt μ D (Drift.conj refl b) z).comp Sd = Ss.comp (centredAt μ D b (-z)) := by
  rw [centredAt, centredAt, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hT,
    correctionAt, correctionAt, shift_conj,
    comp_refl H h (hD.symm refl isSquareSymm_refl _)]

theorem measurePreserving_conj {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) :
    MeasurePreserving (Drift.conj refl) μ μ :=
  ⟨(Drift.continuous_conj refl).measurable, hμ.isotropic refl isSquareSymm_refl⟩

theorem integral_conj {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) {F : Drift → Oper ℓ}
    (hF : Integrable F μ) : Integrable (fun b => F (Drift.conj refl b)) μ ∧
      ∫ b, F (Drift.conj refl b) ∂μ = ∫ b, F b ∂μ := by
  have hp := measurePreserving_conj hμ
  refine ⟨hp.integrable_comp_of_integrable hF, ?_⟩
  have h1 : AEStronglyMeasurable F (μ.map (Drift.conj refl)) := by
    rw [hp.map_eq]; exact hF.aestronglyMeasurable
  have h2 := integral_map hp.measurable.aemeasurable h1
  rw [hp.map_eq] at h2
  exact h2.symm

/-- `𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]` and the reflection, §7.6. -/
theorem pair_refl {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ} (hμ : IsDriftLaw μ Q)
    {D : Drift → Oper ℓ} (hc : Cor μ ℓ A D)
    (hr : ∀ b z, (centredAt μ D (Drift.conj refl b) z).comp Sd =
      Ss.comp (centredAt μ D b (-z))) {X X' : SourceSpace →L[ℝ] LocalSpace ℓ}
    (hX : X.comp Ss = Sd.comp X') (y : Fin 2 → ℤ) :
    (∫ b, ((centredAt μ D b 0).comp X).comp (centredAt μ D b y) ∂μ).comp Sd =
      Ss.comp (∫ b, ((centredAt μ D b 0).comp X').comp (centredAt μ D b (-y)) ∂μ) := by
  obtain ⟨h1, h2⟩ := integral_conj hμ (hc.integrable_pair X 0 y)
  rw [← h2, integral_comp_right h1, integral_comp_left (hc.integrable_pair X' 0 (-y))]
  refine integral_congr_ae (.of_forall fun b => ?_)
  have h3 := hr b 0
  rw [neg_zero] at h3
  have h4 := hr b y
  ext f
  have e1 := fun v => congrArg (fun S : Oper ℓ => S v) h3
  have e2 := fun v => congrArg (fun S : Oper ℓ => S v) h4
  have e3 := fun v => congrArg (fun S : SourceSpace →L[ℝ] LocalSpace ℓ => S v) hX
  simp only [ContinuousLinearMap.comp_apply] at e1 e2 e3 ⊢
  rw [e2, e3, e1]

end

end PlanarDrift.FlowDiff
