module

public import PlanarDrift.Statements.Flow.Corrections
public import PlanarDrift.Proofs.Bg.CondOp.Operator
public import PlanarDrift.Proofs.Model.KilledA.Kernel
public import PlanarDrift.Proofs.Flow.Space.Finite
public import PlanarDrift.Proofs.Flow.Space.Killed
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Closing.Flow2
public import PlanarDrift.Proofs.Closing.Model2
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.Corrections.Stmt` (Definition 7.4, `u.s7.local`, `u.s7.measurable`,
`u.s7.corrections`, §7.2). The operator `E b`, `h ↦ ω(𝖯^U - 𝖧^U)(h - ⨍ h)`, is continuous in
the drift in the operator norm; the corrections are `E b` where its norm is at most `A`, and zero
otherwise. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowSpace

variable {l : ℝ}

/-! ### Subtraction of the mean -/

private noncomputable def oneL2 (hl : 0 < l) : Lp ℝ 2 (squareMeasure 0 l) :=
  indicatorConstLp 2 MeasurableSet.univ
    (by have := Norms.isProbabilityMeasure_squareMeasure (z := 0) hl; exact measure_ne_top _ _) 1

private theorem oneL2_ae (hl : 0 < l) :
    oneL2 hl =ᵐ[volume.restrict (openSquare 0 l)] fun _ => 1 :=
  (ae_square_iff hl).1 (indicatorConstLp_coeFn.trans (by rw [indicator_univ]))

private theorem norm_oneL2 (hl : 0 < l) : ‖oneL2 hl‖ = 1 := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := 0) hl
  rw [oneL2, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

/-- `g ↦ g - ⨍ g` on `L²(U)`. -/
private noncomputable def centre (hl : 0 < l) :
    Lp ℝ 2 (squareMeasure 0 l) →L[ℝ] Lp ℝ 2 (squareMeasure 0 l) :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (oneL2 hl)).smulRight (oneL2 hl)

private theorem centre_apply (hl : 0 < l) (g : Lp ℝ 2 (squareMeasure 0 l)) :
    centre hl g = g - ⟪oneL2 hl, g⟫ • oneL2 hl := rfl

private theorem norm_centre_le (hl : 0 < l) (g : Lp ℝ 2 (squareMeasure 0 l)) :
    ‖centre hl g‖ ≤ 2 * ‖g‖ := by
  rw [centre_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_oneL2, mul_one, two_mul]
  gcongr
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_oneL2, one_mul])

private theorem centre_ae (hl : 0 < l) (g : Lp ℝ 2 (squareMeasure 0 l)) {f : Plane → ℝ}
    (h : g =ᵐ[volume.restrict (openSquare 0 l)] f) :
    centre hl g =ᵐ[volume.restrict (openSquare 0 l)]
      fun x => f x - ⨍ y in openSquare 0 l, f y := by
  have h1 : ⟪oneL2 hl, g⟫ = ⨍ y in openSquare 0 l, f y := by
    rw [oneL2, L2.inner_indicatorConstLp_one, Measure.restrict_univ,
      LocalSpace.setAverage_eq]
    exact integral_congr_ae ((ae_square_iff hl).2 h)
  rw [centre_apply, h1]
  have h2 := (ae_square_iff hl).1 (Lp.coeFn_sub g ((⨍ y in openSquare 0 l, f y) • oneL2 hl))
  have h3 := (ae_square_iff hl).1 (Lp.coeFn_smul (⨍ y in openSquare 0 l, f y) (oneL2 hl))
  filter_upwards [h2, h3, oneL2_ae hl, h] with x a b c d
  rw [a, Pi.sub_apply, b, Pi.smul_apply, c, d, smul_eq_mul, mul_one]

private theorem memLp_centre {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (openSquare 0 l))) :
    MemLp (fun x => f x - ⨍ y in openSquare 0 l, f y) 2 (volume.restrict (openSquare 0 l)) :=
  hf.sub (memLp_const _)

/-! ### The operators `E b` -/

/-- What is used of the operators `E b` before the cut-off. -/
private structure IsLocalFamily (ω : Plane → ℝ) (ℓ : ℕ) (a σ : ℝ)
    (E : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  cont : Continuous E
  fn_eq : ∀ (b : Drift) h, (E b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn

private theorem exists_localFamily (hS : Killed.Solves.Stmt) (hK : Killed.Kernel.Stmt)
    (hC : Killed.Continuous.Stmt) : ∃ Cm : ℕ, ∀ (ω : Plane → ℝ), IsWindow ω →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a σ : ℝ) (ℓ : ℕ), σ ∈ Icc (1 / 2 : ℝ) 2 → 3 ≤ ℓ →
      ∃ E, IsLocalFamily ω ℓ a σ E ∧ ∀ (b : Drift) (h : LocalSpace ℓ), ∃ w : LocalSpace ℓ,
        ‖E b h‖ ≤ Cm * (ℓ : ℝ) ^ Cm * B * ‖w‖ ∧
        w.fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x =>
          killedMean (openSquare 0 ℓ) a b 1 (fun y => h.fn y - ⨍ y' in openSquare 0 ℓ, h.fn y') x -
          killedMean (openSquare 0 ℓ) 0 b (√σ)
            (fun y => h.fn y - ⨍ y' in openSquare 0 ℓ, h.fn y') x := by
  obtain ⟨Cm, hCm⟩ := exists_product
  refine ⟨Cm, fun ω hω => ?_⟩
  obtain ⟨B₁, hB₁⟩ := hω.test.contDiff.continuous.bounded_above_of_compact_support hω.test.compact
  obtain ⟨B₂, hB₂⟩ := (hω.test.contDiff.continuous_fderiv
    (by simp)).bounded_above_of_compact_support (hω.test.compact.fderiv (𝕜 := ℝ))
  refine ⟨max B₁ B₂, (norm_nonneg _).trans ((hB₁ 0).trans (le_max_left _ _)),
    fun a σ ℓ hσ hℓ => ?_⟩
  have hl3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl : (0 : ℝ) < ℓ := by linarith
  obtain ⟨M, hM, hMf⟩ := hCm ℓ hℓ ω (max B₁ B₂) (hω.test.contDiff.of_le (by exact_mod_cast le_top))
    hω.test.support fun x => ⟨(hB₁ x).trans (le_max_left _ _), (hB₂ x).trans (le_max_right _ _)⟩
  have hσ0 : 0 < √σ := Real.sqrt_pos.2 (by linarith [hσ.1])
  obtain ⟨T₁, ⟨A₁, hA₁⟩, hc₁, hf₁⟩ := exists_killedOperator hS hK hC hl a one_pos
  obtain ⟨T₂, ⟨A₂, hA₂⟩, hc₂, hf₂⟩ := exists_killedOperator hS hK hC hl 0 hσ0
  have hdat (h : LocalSpace ℓ) : MemLp h.fn 2 (volume.restrict (openSquare 0 ℓ)) :=
    (memLp_fn hl h).restrict _
  have hw (b : Drift) (h : LocalSpace ℓ) :
      ((T₁ b - T₂ b) (centre hl (LocalSpace.toLp ℓ h))).fn
        =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x =>
          killedMean (openSquare 0 ℓ) a b 1 (fun y => h.fn y - ⨍ y' in openSquare 0 ℓ, h.fn y') x -
          killedMean (openSquare 0 ℓ) 0 b (√σ)
            (fun y => h.fn y - ⨍ y' in openSquare 0 ℓ, h.fn y') x := by
    have h1 := centre_ae hl (LocalSpace.toLp ℓ h) (fn_ae h).symm
    rw [sub_apply]
    filter_upwards [ae_restrict_of_ae (fn_sub hl (T₁ b (centre hl (LocalSpace.toLp ℓ h)))
        (T₂ b (centre hl (LocalSpace.toLp ℓ h)))),
      hf₁ b _ _ (memLp_centre (hdat h)) h1, hf₂ b _ _ (memLp_centre (hdat h)) h1] with x c d e
    rw [c, d, e]
  refine ⟨fun b => ((M.comp (T₁ b - T₂ b)).comp (centre hl)).comp (LocalSpace.toLp ℓ),
    ⟨?_, fun b h => ?_⟩, fun b h => ⟨_, M.le_of_opNorm_le hM _, hw b h⟩⟩
  · obtain ⟨n, φ, f, hφ⟩ := Flow.SpaceFinite.proof ℓ hl
    refine Bg.OperatorContinuity.proof Drift (LocalSpace ℓ) (Lp ℝ 2 (squareMeasure 0 ℓ)) SourceSpace
      (fun b => (M.comp (T₁ b - T₂ b)).comp (centre hl)) (‖M‖ * (A₁ + A₂) * ‖centre hl‖)
      (fun b => ?_) (fun g => ?_) (LocalSpace.toLp ℓ) n φ f hφ
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hA₁ b) (hA₂ b))
    · exact M.continuous.comp ((hc₁ (centre hl g)).sub (hc₂ (centre hl g)))
  · refine (hMf _).trans ?_
    have h1 := (ae_restrict_iff' (LocalSpace.isOpen_square 0 ℓ).measurableSet).1 (hw b h)
    filter_upwards [h1] with x hx
    rw [localDifference]
    by_cases hxU : x ∈ openSquare 0 ℓ
    · exact congrArg (ω x * ·) (hx hxU)
    · have : ω x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hxU (Hoelder.openSquare_mono 0 (by linarith) (hω.test.support h))
      rw [this, zero_mul, zero_mul]

/-! ### Locality and symmetries -/

private theorem IsLocalFamily.local_eq {ω : Plane → ℝ} {ℓ : ℕ} {a σ : ℝ}
    {E : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (h : IsLocalFamily ω ℓ a σ E)
    (hL : Killed.Local.Stmt) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (b : Drift) :
    E (Drift.cut (openSquare 0 ℓ) b) = E b := by
  have hU := (LocalSpace.isOpen_square 0 (ℓ : ℝ)).measurableSet
  have h0 : ∀ᵐ x ∂volume.restrict (openSquare 0 (ℓ : ℝ)),
      Drift.cut (openSquare 0 ℓ) b x = b x := by
    refine (ae_restrict_iff' hU).2 ?_
    filter_upwards [Drift.cut_ae_eq b hU] with x hx hxU
    rw [hx, indicator_of_mem hxU]
  have hk (η r : ℝ) (hr : 0 < r) (f : Plane → ℝ) (x : Plane) :
      killedMean (openSquare 0 ℓ) η (Drift.cut (openSquare 0 ℓ) b) r f x =
        killedMean (openSquare 0 ℓ) η b r f x := by
    have h1 := (hL (openSquare 0 ℓ) η (r ^ 2)⁻¹ _ b (LocalSpace.isOpen_square _ _)
      (.inl (by positivity)) (Drift.cut (openSquare 0 ℓ) b).measurable_coe
      (Drift.cut (openSquare 0 ℓ) b).norm_value_le b.measurable_coe b.norm_value_le h0).1 x
    rw [killedMean, killedMean, killedLaw, killedLaw, h1]
  have hσ0 : 0 < √σ := Real.sqrt_pos.2 (by linarith [hσ.1])
  refine ContinuousLinearMap.ext fun f => source_ext ?_
  refine (h.fn_eq _ f).trans (EventuallyEq.trans (.of_forall fun x => ?_) (h.fn_eq b f).symm)
  rw [localDifference, localDifference, hk _ _ one_pos, hk _ _ hσ0]

private theorem window_symm {ω : Plane → ℝ} (hω : IsWindow ω) {O : Plane ≃ₗᵢ[ℝ] Plane}
    (hO : IsSquareSymm O) (x : Plane) : ω (O x) = ω x := by
  obtain ⟨τ, ε, hε, h⟩ := exists_signed_perm hO
  have e (y : Plane) : y = !₂[y 0, y 1] := by ext i; fin_cases i <;> rfl
  have h1 (s t : ℝ) : ω !₂[-s, t] = ω !₂[s, t] := by simpa using (hω.symm !₂[s, t]).1
  have h2 (s t : ℝ) : ω !₂[t, s] = ω !₂[s, t] := by simpa using (hω.symm !₂[s, t]).2
  have h3 (s t : ℝ) : ω !₂[s, -t] = ω !₂[s, t] := by rw [h2, h1, h2]
  have h4 (s t : ℝ) : ω !₂[ε 0 * s, ε 1 * t] = ω !₂[s, t] := by
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h5 | h5 <;>
      simp only [h0, h5, one_mul, neg_one_mul, h1, h3]
  have h6 : ω (O x) = ω !₂[x (τ 0), x (τ 1)] := by rw [e (O x), h, h, h4]
  have key : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  have hne : τ 0 ≠ τ 1 := fun h => by simpa using τ.injective h
  rw [h6]
  rcases key _ _ hne with ⟨h0, h5⟩ | ⟨h0, h5⟩ <;> rw [h0, h5]
  · exact congrArg ω (e x).symm
  · exact (h2 (x 0) (x 1)).trans (congrArg ω (e x).symm)

private theorem killedMean_conj (hL : Killed.Local.Stmt) (hA : Killed.Affine.Stmt)
    {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (f : Plane → ℝ) (x : Plane) :
    killedMean (openSquare 0 l) η (Drift.conj O b) r (fun y => f (O y)) x =
      killedMean (openSquare 0 l) η b r f (O x) := by
  have hOm : Measurable fun y => O.symm (b (O y)) :=
    O.symm.continuous.measurable.comp (b.measurable_coe.comp O.continuous.measurable)
  have hO1 (y : Plane) : ‖O.symm (b (O y))‖ ≤ 1 := by
    rw [O.symm.norm_map]; exact b.norm_value_le _
  have h1 := (hL (openSquare 0 l) η (r ^ 2)⁻¹ _ _ (LocalSpace.isOpen_square _ _)
    (.inl (by positivity)) (Drift.conj O b).measurable_coe
    (Drift.conj O b).norm_value_le hOm hO1 (ae_restrict_of_ae (Drift.conj_ae_eq b O))).1 x
  have h2 := (hA (openSquare 0 l) η (r ^ 2)⁻¹ 1 b (fun y => O.symm (b (O y))) O 0
    (LocalSpace.isOpen_square _ _) (.inl (by positivity)) one_pos b.measurable_coe
    b.norm_value_le (by simp)).2.2 r hr x
  simp only [zero_add, one_smul, one_mul, div_one] at h2
  have h3 : (fun y => O y) ⁻¹' openSquare 0 l = openSquare 0 l := preimage_square_zero hO l
  rw [h3] at h2
  rw [killedMean, killedMean, h2, O.toHomeomorph.measurableEmbedding.integral_map
    (f := fun y => O y) f, killedLaw, h1]
  rfl

private theorem IsLocalFamily.symm {ω : Plane → ℝ} {ℓ : ℕ} {a σ : ℝ}
    {E : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (h : IsLocalFamily ω ℓ a σ E) (hω : IsWindow ω)
    (hS : Killed.Solves.Stmt) (hL : Killed.Local.Stmt) (hA : Killed.Affine.Stmt)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hℓ : 3 ≤ ℓ) {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O)
    (b : Drift) : CommutesWith O (E b) (E (Drift.conj O b)) := by
  intro f f' hf
  have hl3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl : (0 : ℝ) < ℓ := by linarith
  have hσ0 : 0 < √σ := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hmean : ⨍ y in openSquare 0 (ℓ : ℝ), f'.fn y = ⨍ y in openSquare 0 (ℓ : ℝ), f.fn y := by
    rw [LocalSpace.setAverage_eq, LocalSpace.setAverage_eq,
      ← (measurePreserving_square (l := ℓ) hO).integral_comp O.toHomeomorph.measurableEmbedding
        f.fn]
    exact integral_congr_ae ((ae_square_iff hl).2 (ae_restrict_of_ae hf))
  have hdat : MemLp f'.fn 2 (volume.restrict (openSquare 0 (ℓ : ℝ))) :=
    (memLp_fn hl f').restrict _
  have hk (η r : ℝ) (hr : 0 < r) : killedMean (openSquare 0 ℓ) η (Drift.conj O b) r
      (fun y => f'.fn y - ⨍ y' in openSquare 0 (ℓ : ℝ), f'.fn y')
        =ᵐ[volume.restrict (openSquare 0 (ℓ : ℝ))] fun x => killedMean (openSquare 0 ℓ) η b r
      (fun y => f.fn y - ⨍ y' in openSquare 0 (ℓ : ℝ), f.fn y') (O x) := by
    refine (killedMean_congr hS hr _ (memLp_centre hdat)
      (g := fun y => (fun y => f.fn y - ⨍ y' in openSquare 0 (ℓ : ℝ), f.fn y') (O y)) ?_).trans
      (.of_forall fun x => killedMean_conj hL hA hO hr b
        (fun y => f.fn y - ⨍ y' in openSquare 0 (ℓ : ℝ), f.fn y') x)
    filter_upwards [ae_restrict_of_ae hf] with y hy
    rw [hy, hmean, Function.comp_apply]
  refine (h.fn_eq _ f').trans (EventuallyEq.trans ?_
    (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (h.fn_eq b f)).symm)
  have hU := (LocalSpace.isOpen_square 0 (ℓ : ℝ)).measurableSet
  filter_upwards [(ae_restrict_iff' hU).1 (hk a 1 one_pos), (ae_restrict_iff' hU).1 (hk 0 _ hσ0)]
    with x h1 h2
  rw [Function.comp_apply, localDifference, localDifference, window_symm hω hO]
  by_cases hxU : x ∈ openSquare 0 (ℓ : ℝ)
  · rw [h1 hxU, h2 hxU]
  · have : ω x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hxU (Hoelder.openSquare_mono 0 (by linarith) (hω.test.support h))
    rw [this, zero_mul, zero_mul]

private theorem norm_le_of_commutesWith {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O)
    (hl : 0 < l) {T T' : LocalSpace l →L[ℝ] SourceSpace} (h : CommutesWith O T T') :
    ‖T'‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f' => ?_
  obtain ⟨S, hS, hSf⟩ := exists_symmetry (symm_isSquareSymm hO) hl
  obtain ⟨S₃, hS₃, hSf₃⟩ := exists_symmetry hO (l := 3) (by norm_num)
  have h1 : f'.fn =ᵐ[volume] (S f').fn ∘ O :=
    (EventuallyEq.trans (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hSf f'))
      (.of_forall fun x => by simp)).symm
  have h2 := h (S f') f' h1
  have h3 : SourceSpace.incl (T' f') = S₃ (SourceSpace.incl (T (S f'))) := by
    refine eq_of_fn (by norm_num) (ae_restrict_of_ae ?_)
    refine (source_fn_ae _).symm.trans (h2.trans (EventuallyEq.trans ?_ (hSf₃ _).symm))
    exact O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (source_fn_ae _)
  calc ‖T' f'‖ = ‖SourceSpace.incl (T' f')‖ := (SourceSpace.norm_incl _).symm
    _ ≤ ‖SourceSpace.incl (T (S f'))‖ := by rw [h3]; exact hS₃ _
    _ = ‖T (S f')‖ := SourceSpace.norm_incl _
    _ ≤ ‖T‖ * ‖S f'‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ‖f'‖ := by gcongr; exact hS f'

private theorem conj_conj_symm (O : Plane ≃ₗᵢ[ℝ] Plane) (b : Drift) :
    Drift.conj O.symm (Drift.conj O b) = b := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.conj_ae_eq (Drift.conj O b) O.symm,
    O.symm.measurePreserving.quasiMeasurePreserving.ae (Drift.conj_ae_eq b O)] with x h1 h2
  rw [h1, h2]
  simp

/-! ### The bound in good cells -/

private theorem norm_centred_le (hl : 0 < l) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare 0 l) f p) :
    IsH1 (openSquare 0 l) (fun x => f x - ⨍ y in openSquare 0 l, f y) p ∧
      funNorm (1 / 10) 0 l (fun x => f x - ⨍ y in openSquare 0 l, f y) p ≤
        2 * funNorm (1 / 10) 0 l f p := by
  constructor
  · have h1 := h.sub (IsH1.const (⨍ y in openSquare 0 l, f y))
    rw [sub_zero] at h1
    exact h1
  · have hg := LocalSpace.memLp_squareMeasure h.memLp
    have h1 := centre_ae hl (hg.toLp f) ((ae_square_iff hl).1 hg.coeFn_toLp)
    have h2 := norm_centre_le hl (hg.toLp f)
    rw [Lp.norm_def, Lp.norm_toLp, eLpNorm_congr_ae ((ae_square_iff hl).2 h1)] at h2
    have h3 : avgNorm 2 0 l (fun x => f x - ⨍ y in openSquare 0 l, f y) ≤ 2 * avgNorm 2 0 l f := by
      have m := LocalSpace.memLp_squareMeasure (memLp_centre h.memLp)
      have h4 := ENNReal.ofReal_le_ofReal h2
      rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal m.eLpNorm_ne_top,
        ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ENNReal.ofReal_ofNat] at h4
    rw [funNorm, funNorm, mul_add]
    refine add_le_add h3 ?_
    exact le_mul_of_one_le_left zero_le (by norm_num)

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
/-- Definition 7.4, §7.2. -/
theorem Flow.Corrections.proof_of (hC : Killed.Continuous.Stmt) : Flow.Corrections.Stmt := by
  have hS := Killed.Solves.proof
  have hL := Killed.Local.proof
  have hA := Killed.Affine.proof
  obtain ⟨Cm, hfam⟩ := exists_localFamily hS Killed.Kernel.proof hC
  obtain ⟨Cp, hpatch⟩ := Flow.Patch.proof
  refine ⟨Cm + Cp, fun ω hω => ?_⟩
  obtain ⟨B, hB, hfam⟩ := hfam ω hω
  refine ⟨2 * Cm * B, fun a σ A ℓ ha hσ hA0 hodd hℓ => ?_⟩
  obtain ⟨E, hE, hEw⟩ := hfam a σ ℓ hσ hℓ
  have hl3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl : (0 : ℝ) < ℓ := by linarith
  have hcut := Bg.OperatorCut.proof Drift (LocalSpace ℓ) SourceSpace E A hE.cont hA0
  have hnorm (O : Plane ≃ₗᵢ[ℝ] Plane) (hO : IsSquareSymm O) (b : Drift) :
      ‖E (Drift.conj O b)‖ = ‖E b‖ := by
    refine le_antisymm (norm_le_of_commutesWith hO hl (hE.symm hω hS hL hA hσ hℓ hO b)) ?_
    have h := norm_le_of_commutesWith (symm_isSquareSymm hO) hl
      (hE.symm hω hS hL hA hσ hℓ (symm_isSquareSymm hO) (Drift.conj O b))
    rwa [conj_conj_symm] at h
  have hone (b : Drift) : E b (LocalSpace.one ℓ) = 0 := by
    obtain ⟨w, hw, hwf⟩ := hEw b (LocalSpace.one ℓ)
    have h1 : (LocalSpace.one ℓ).fn =ᵐ[volume.restrict (openSquare 0 (ℓ : ℝ))] fun _ => 1 :=
      fn_ofH1 hl _
    have h2 : ⨍ y in openSquare 0 (ℓ : ℝ), (LocalSpace.one ℓ).fn y = 1 := by
      have := Norms.isProbabilityMeasure_squareMeasure (z := 0) hl
      rw [LocalSpace.setAverage_eq, integral_congr_ae ((ae_square_iff hl).2 h1)]
      simp
    have h3 (η r : ℝ) (hr : 0 < r) : killedMean (openSquare 0 ℓ) η b r
        (fun y => (LocalSpace.one ℓ).fn y - ⨍ y' in openSquare 0 (ℓ : ℝ), (LocalSpace.one ℓ).fn y')
        =ᵐ[volume.restrict (openSquare 0 (ℓ : ℝ))] fun _ => 0 := by
      refine (killedMean_congr hS hr b (g := fun _ => 0) (((memLp_fn hl _).restrict _).sub
        (memLp_const _)) ?_).trans (.of_forall fun x => by simp [killedMean])
      filter_upwards [h1] with x hx
      rw [Pi.sub_apply, hx, h2, sub_self]
    have h4 : w = 0 := by
      refine eq_of_fn hl ?_
      have h5 := ae_restrict_of_ae (s := openSquare 0 (ℓ : ℝ)) (fn_smul hl 0 w)
      rw [zero_smul] at h5
      filter_upwards [hwf, h3 a 1 one_pos, h3 0 (√σ) (Real.sqrt_pos.2 (by linarith [hσ.1])), h5]
        with x c d e f
      rw [c, d, e, f, sub_zero, zero_mul]
    rw [h4, norm_zero, mul_zero] at hw
    exact norm_le_zero_iff.1 hw
  set S : Set Drift := {b | ‖E b‖ ≤ A} with hSdef
  have hmem (b : Drift) (h : b ∈ S) : S.indicator E b = E b := indicator_of_mem h _
  have hnot (b : Drift) (h : b ∉ S) : S.indicator E b = 0 := indicator_of_notMem h _
  refine ⟨S.indicator E, ⟨hcut.1, hcut.2.1, fun b => ?_, fun b => ?_, fun O hO b f f' hf => ?_⟩,
    fun b => ?_, fun b δ hδ h1 h2 hgood h => ?_⟩
  · by_cases hb : b ∈ S
    · rw [hmem b hb, hone]
    · rw [hnot b hb, zero_apply]
  · have h := hE.local_eq hL hσ b
    by_cases hb : b ∈ S
    · rw [hmem b hb, hmem _ (by rw [hSdef, mem_ofPred_eq, h]; exact hb), h]
    · rw [hnot b hb, hnot _ (by rw [hSdef, mem_ofPred_eq, h]; exact hb)]
  · by_cases hb : b ∈ S
    · rw [hmem b hb, hmem _ (by rw [hSdef, mem_ofPred_eq, hnorm O hO]; exact hb)]
      exact hE.symm hω hS hL hA hσ hℓ hO b f f' hf
    · rw [hnot b hb, hnot _ (by rw [hSdef, mem_ofPred_eq, hnorm O hO]; exact hb), zero_apply,
        zero_apply]
      have h0 : (0 : SourceSpace).fn =ᵐ[volume] fun _ => 0 := by
        refine (sourceL2_ae 0).symm.trans ?_
        rw [map_zero]
        exact Lp.coeFn_zero _ _ _
      exact h0.trans (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp h0).symm
  · by_cases hb : b ∈ S
    · exact .inr fun h => by rw [hmem b hb]; exact hE.fn_eq b h
    · exact .inl (hnot b hb)
  · suffices hb : b ∈ S by rw [hmem b hb]; exact hE.fn_eq b h
    have hl1 : (1 : ℝ) ≤ ℓ := by linarith
    have hsmall : (ℓ : ℝ) ^ Cp * δ ≤ 1 := le_trans (by gcongr; omega) h1
    have hbd : 0 ≤ Cm * (ℓ : ℝ) ^ Cm * B * ((ℓ : ℝ) ^ Cp * δ * 2) := by positivity
    refine (ContinuousLinearMap.opNorm_le_bound (E b) hbd fun g => ?_).trans (le_trans
      (le_of_eq (by rw [pow_add]; ring)) h2)
    induction g using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih v =>
      obtain ⟨⟨f, p⟩, hv⟩ := v
      have hf : IsH1 (openSquare 0 (ℓ : ℝ)) f p := hv
      change ‖E b (LocalSpace.ofH1 hf)‖ ≤ _ * ‖LocalSpace.ofH1 hf‖
      obtain ⟨w, hw, hwf⟩ := hEw b (LocalSpace.ofH1 hf)
      refine hw.trans ?_
      rw [mul_assoc (Cm * (ℓ : ℝ) ^ Cm * B)]
      gcongr
      obtain ⟨hf1, hf2⟩ := norm_centred_le hl hf
      obtain ⟨q, hq, hqn⟩ := hpatch a σ δ b 0 ℓ ha b.measurable_coe b.norm_value_le hσ hδ hodd hℓ
        hsmall hgood _ p hf1
      have hc : (fun y => (LocalSpace.ofH1 hf).fn y -
          ⨍ y' in openSquare 0 (ℓ : ℝ), (LocalSpace.ofH1 hf).fn y')
          =ᵐ[volume.restrict (openSquare 0 (ℓ : ℝ))]
          fun y => f y - ⨍ y' in openSquare 0 (ℓ : ℝ), f y' := by
        have h5 : ⨍ y' in openSquare 0 (ℓ : ℝ), (LocalSpace.ofH1 hf).fn y' =
            ⨍ y' in openSquare 0 (ℓ : ℝ), f y' := average_congr (fn_ofH1 hl hf)
        filter_upwards [fn_ofH1 hl hf] with y hy
        rw [hy, h5]
      have hcm : MemLp (fun y => (LocalSpace.ofH1 hf).fn y -
          ⨍ y' in openSquare 0 (ℓ : ℝ), (LocalSpace.ofH1 hf).fn y') 2
          (volume.restrict (openSquare 0 (ℓ : ℝ))) := hf1.memLp.ae_eq hc.symm
      have hwq : w = LocalSpace.ofH1 hq.toIsH1 := by
        refine eq_of_fn hl (hwf.trans (EventuallyEq.trans ?_ (fn_ofH1 hl _).symm))
        filter_upwards [killedMean_congr (η := a) hS one_pos b hcm hc,
          killedMean_congr (η := 0) hS (Real.sqrt_pos.2 (by linarith [hσ.1]) : 0 < √σ) b hcm hc]
          with x h6 h7
        rw [h6, h7]
      have hfin := LocalSpace.funNorm_ne_top (s := 1 / 10) hf
      rw [hwq, LocalSpace.norm_ofH1, LocalSpace.norm_ofH1]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hqn.trans ?_)
      rw [ENNReal.ofReal_mul (p := (ℓ : ℝ) ^ Cp * δ * 2) (by positivity),
        ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (p := (ℓ : ℝ) ^ Cp * δ) (by positivity),
        mul_assoc, ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hf2 _

end PlanarDrift
