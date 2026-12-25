module

public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.Space.Multiply
public import PlanarDrift.Proofs.Flow.Space.Operator
public import PlanarDrift.Proofs.Flow.Space.Squares
public import PlanarDrift.Proofs.Flow.Space.Symmetry
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.SpaceMaps.Stmt` (`b.s7.localspace`, §7.1, §7.2): extension by zero,
restriction, multiplication by a cut-off and the symmetries, as bounded operators between the spaces
of data and sources. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowBonds (fn_outside)

namespace PlanarDrift.FlowSpace

/-! ### Linear maps on pairs -/

private noncomputable def shiftPair (x : Plane) :
    ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)) where
  toFun v := (fun y => v.1 (y + x), fun y => v.2 (y + x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def indPair (S : Set Plane) :
    ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)) where
  toFun v := (S.indicator v.1, S.indicator v.2)
  map_add' _ _ := Prod.ext (indicator_add _ _ _) (indicator_add _ _ _)
  map_smul' c v := Prod.ext (indicator_const_smul S c v.1) (indicator_const_smul S c v.2)

private noncomputable def isoPair (O : Plane ≃ₗᵢ[ℝ] Plane) :
    ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)) where
  toFun v := (fun y => v.1 (O y), fun y => O.symm (v.2 (O y)))
  map_add' v w := Prod.ext rfl (funext fun y => by simp)
  map_smul' c v := Prod.ext rfl (funext fun y => by simp)

private theorem isH1_shift {U : Set Plane} {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U f p)
    (x : Plane) : IsH1 ((fun y => y + x) ⁻¹' U) (fun y => f (y + x)) (fun y => p (y + x)) := by
  have h1 := h.comp_affine x (one_ne_zero (α := ℝ))
  simpa only [one_smul, add_comm x] using h1

private theorem preimage_shift (x : Plane) (l : ℝ) :
    (fun y => y + x) ⁻¹' openSquare x l = openSquare 0 l := by
  ext y; simp [openSquare]

/-! ### The operators of `L²(ℝ²)` -/

private noncomputable def shiftL2 (x : Plane) :
    Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun y => y + x)
    (measurePreserving_add_right volume x)).toContinuousLinearMap

private theorem shiftL2_ae (x : Plane) (g : Lp ℝ 2 (volume : Measure Plane)) :
    shiftL2 x g =ᵐ[volume] fun y => g (y + x) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume x)

private noncomputable def isoL2 (O : Plane ≃ₗᵢ[ℝ] Plane) :
    Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ ℝ O O.measurePreserving).toContinuousLinearMap

private theorem isoL2_ae (O : Plane ≃ₗᵢ[ℝ] Plane) (g : Lp ℝ 2 (volume : Measure Plane)) :
    isoL2 O g =ᵐ[volume] fun y => g (O y) :=
  Lp.coeFn_compMeasurePreserving g O.measurePreserving

private theorem ae_shift {f g : Plane → ℝ} (h : f =ᵐ[volume] g) (x : Plane) :
    (fun y => f (y + x)) =ᵐ[volume] fun y => g (y + x) :=
  (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp h

private theorem ae_iso {f g : Plane → ℝ} (h : f =ᵐ[volume] g) (O : Plane ≃ₗᵢ[ℝ] Plane) :
    (fun y => f (O y)) =ᵐ[volume] fun y => g (O y) :=
  O.measurePreserving.quasiMeasurePreserving.ae_eq_comp h

/-! ### Restriction, (iii) -/

theorem exists_restriction : ∃ C : ℕ, ∀ (ℓ ℓ' : ℕ) (x : Fin 2 → ℤ), 3 ≤ ℓ → ℓ + 2 * ‖x‖ ≤ ℓ' →
    ∃ J : LocalSpace ℓ' →L[ℝ] LocalSpace ℓ, ‖J‖ ≤ C * (ℓ' : ℝ) ^ C ∧
      ∀ w, (J w).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y => w.fn (y + latticePoint x) := by
  obtain ⟨C, hC⟩ := exists_funNorm_indicator_le
  refine ⟨C, fun ℓ ℓ' x hℓ hx => ?_⟩
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hll : (ℓ : ℝ) ≤ ℓ' := by linarith [norm_nonneg x]
  have hsub : openSquare (latticePoint x) ℓ ⊆ openSquare 0 ℓ' := by
    intro y hy i
    have h1 := hy i
    have h2 : |(x i : ℝ)| ≤ ‖x‖ := by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm x i
    have h4 := abs_add_le (y i - x i) (x i)
    simp only [latticePoint] at h1
    rw [sub_add_cancel] at h4
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  refine Exists.elim (exists_operator (l := ℓ') (l' := ℓ) (by linarith) (by linarith)
    (shiftPair (latticePoint x)) (fun f p h => ?_) (C := C * (ℓ' : ℝ) ^ C) (by positivity)
    (fun f p h => ?_) (shiftL2 (latticePoint x)) (fun f p h g hg => ?_)) fun J hJ0 => ?_
  · have h1 := isH1_shift (Bg.H1Restrict.proof _ _ (LocalSpace.isOpen_square _ _) hsub f p h)
      (latticePoint x)
    rwa [preimage_shift] at h1
  · have h1 := hC 0 (latticePoint x) ℓ' ℓ ℓ' (by linarith) (by linarith) le_rfl hll f p
    refine (funNorm_shift (by linarith) _ f p).trans_le (le_trans (le_of_eq ?_) h1)
    have e {E : Type} [Zero E] (f : Plane → E) :
        f =ᵐ[volume.restrict (openSquare (latticePoint x) ℓ)] (openSquare 0 ℓ').indicator f :=
      (ae_restrict_iff' (LocalSpace.isOpen_square _ _).measurableSet).2
        (.of_forall fun y hy => (indicator_of_mem (hsub hy) f).symm)
    exact Norms.funNorm_congr _ (e f) (e p)
  · refine (ae_eq_restrict ((shiftL2_ae _ g).trans (ae_shift hg _)) _).trans ?_
    refine (ae_restrict_iff' (LocalSpace.isOpen_square _ _).measurableSet).2
      (.of_forall fun y hy => indicator_of_mem (hsub ?_) f)
    rwa [← preimage_shift (latticePoint x)] at hy
  · obtain ⟨hJ, hJf⟩ := hJ0
    refine ⟨J, hJ, fun w => (hJf w).trans (ae_eq_restrict ?_ _)⟩
    exact (shiftL2_ae _ _).trans (ae_shift (dataL2_ae _ w) _)

/-! ### The product with a cut-off, (ii) -/

/-- An operator into the data of side three whose values vanish outside `(-1,1)²` is an operator
into the sources. -/
theorem exists_sourceOperator {l C : ℝ} (hC : 0 ≤ C) (J : LocalSpace l →L[ℝ] LocalSpace 3)
    (hJ : ‖J‖ ≤ C) (F : LocalSpace l → Plane → ℝ) (hF : ∀ w, (J w).fn =ᵐ[volume] F w)
    (h0 : ∀ w, ∀ x ∉ openSquare 0 2, F w x = 0) :
    ∃ M : LocalSpace l →L[ℝ] SourceSpace, ‖M‖ ≤ C ∧ ∀ w, (M w).fn =ᵐ[volume] F w := by
  have hk (w : LocalSpace l) : outerPart (J w) = 0 := outerPart_eq_zero (by
    filter_upwards [hF w] with x hx hx2
    rw [hx, h0 w x hx2])
  let M : LocalSpace l →L[ℝ] SourceSpace := J.codRestrict outerPart.toLinearMap.ker hk
  have hM (w : LocalSpace l) : SourceSpace.incl (M w) = J w := rfl
  refine ⟨M, ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_, fun w => ?_⟩
  · rw [← SourceSpace.norm_incl, hM]
    exact J.le_of_opNorm_le hJ w
  · refine (source_fn_ae _).trans ?_
    rw [hM]
    exact hF w

theorem exists_product : ∃ C : ℕ, ∀ ℓ : ℕ, 3 ≤ ℓ → ∀ (χ : Plane → ℝ) (B : ℝ), ContDiff ℝ 1 χ →
    tsupport χ ⊆ openSquare 0 2 → (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) →
    ∃ M : LocalSpace ℓ →L[ℝ] SourceSpace, ‖M‖ ≤ C * (ℓ : ℝ) ^ C * B ∧
      ∀ w, (M w).fn =ᵐ[volume] fun y => χ y * w.fn y := by
  obtain ⟨C₁, h1⟩ := exists_funNorm_indicator_le
  obtain ⟨C₂, hC₂, h2⟩ := exists_funNorm_mulPair_le
  obtain ⟨n, hn⟩ := exists_nat_ge (C₂ * C₁)
  refine ⟨max n C₁, fun ℓ hℓ χ B hχ hs hB => ?_⟩
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hsub := Hoelder.openSquare_mono (0 : Plane) h3
  have hχ0 (x : Plane) (hx : x ∉ openSquare 0 2) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  obtain ⟨T, hT⟩ := exists_mulL2 hχ.continuous fun x => (hB x).1
  have hbd : C₂ * B * (C₁ * (ℓ : ℝ) ^ C₁) ≤ (max n C₁ : ℕ) * (ℓ : ℝ) ^ max n C₁ * B := by
    have e1 : (C₂ * C₁ : ℝ) ≤ (max n C₁ : ℕ) := hn.trans (by exact_mod_cast le_max_left _ _)
    have e2 : (ℓ : ℝ) ^ C₁ ≤ (ℓ : ℝ) ^ max n C₁ :=
      pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    calc _ = C₂ * C₁ * (ℓ : ℝ) ^ C₁ * B := by ring
      _ ≤ _ := by gcongr
  refine Exists.elim (exists_operator (l := ℓ) (l' := 3) (by linarith) (by norm_num)
    (mulPair χ) (fun f p h => ?_) (C := C₂ * B * (C₁ * (ℓ : ℝ) ^ C₁)) (by positivity)
    (fun f p h => ?_) T (fun f p h g hg => ?_)) fun J hJ0 => ?_
  · exact isH1_mulPair hχ hB (Bg.H1Restrict.proof _ _ (LocalSpace.isOpen_square _ _) hsub f p h)
  · have h4 := Bg.H1Restrict.proof _ _ (LocalSpace.isOpen_square _ _) hsub f p h
    refine (h2 χ B hχ hB f p h4).trans ?_
    rw [ENNReal.ofReal_mul (p := C₂ * B) (by positivity), mul_assoc]
    refine mul_le_mul_right ?_ (ENNReal.ofReal (C₂ * B))
    have h5 := h1 0 0 ℓ 3 ℓ (by linarith) (by norm_num) le_rfl h3 f p
    refine le_trans (le_of_eq ?_) h5
    have e {E : Type} [Zero E] (f : Plane → E) :
        f =ᵐ[volume.restrict (openSquare 0 3)] (openSquare 0 ℓ).indicator f :=
      (ae_restrict_iff' (LocalSpace.isOpen_square _ _).measurableSet).2
        (.of_forall fun y hy => (indicator_of_mem (hsub hy) f).symm)
    exact Norms.funNorm_congr _ (e f) (e p)
  · refine (ae_eq_restrict (hT g) _).trans ?_
    filter_upwards [ae_eq_restrict hg (openSquare 0 3),
      ae_restrict_mem (LocalSpace.isOpen_square (0 : Plane) 3).measurableSet] with y h4 h5
    rw [h4, indicator_of_mem (hsub h5)]
    rfl
  · obtain ⟨hJ, hJf⟩ := hJ0
    refine exists_sourceOperator (by positivity) J (hJ.trans hbd) _ (fun w => ?_)
      fun w x hx => by rw [hχ0 x hx, zero_mul]
    refine fn_ae_of_restrict _ ((hJf w).trans (ae_eq_restrict ((hT _).trans ?_) _)) fun x hx => ?_
    · filter_upwards [dataL2_ae _ w] with x hx
      rw [hx]
    · rw [hχ0 x fun h => hx (Hoelder.openSquare_mono 0 (by norm_num) h), zero_mul]

/-! ### Extension by zero, (i) -/

private theorem closure_square_two_subset :
    closure (openSquare (0 : Plane) 2) ⊆ openSquare 0 3 := by
  have hc : IsClosed {x : Plane | ∀ i : Fin 2, |x i| ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hs : openSquare (0 : Plane) 2 ⊆ {x : Plane | ∀ i : Fin 2, |x i| ≤ 1} := fun x hx i => by
    have h := hx i
    simp only [PiLp.zero_apply, sub_zero] at h
    linarith
  refine (closure_minimal hs hc).trans fun x hx i => ?_
  have h : |x i| ≤ 1 := hx i
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- A test function in the square of side three which is one in `(-1,1)²`. -/
theorem exists_cutoff : ∃ (χ : Plane → ℝ) (B : ℝ), IsTest (openSquare 0 3) χ ∧
    (∀ x ∈ openSquare 0 2, χ x = 1) ∧ ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B := by
  obtain ⟨χ, h1, h2⟩ := Spaces.exists_isTest_one_nhds
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Spaces.isBounded_openSquare (0 : Plane) 2).closure) (LocalSpace.isOpen_square 0 3)
    closure_square_two_subset
  obtain ⟨B₁, hB₁⟩ := h1.contDiff.continuous.bounded_above_of_compact_support h1.compact
  obtain ⟨B₂, hB₂⟩ := (h1.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h1.compact.fderiv (𝕜 := ℝ))
  exact ⟨χ, max B₁ B₂, h1, fun x hx => (h2 x (subset_closure hx)).eq_of_nhds,
    fun x => ⟨(hB₁ x).trans (le_max_left _ _), (hB₂ x).trans (le_max_right _ _)⟩⟩

/-- The product with `χ`, extended by zero and shifted. -/
private noncomputable def extPair (x : Plane) (χ : Plane → ℝ) :
    ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)) :=
  shiftPair x ∘ₗ indPair (openSquare 0 3) ∘ₗ mulPair χ

private theorem extPair_fst (x : Plane) (χ f : Plane → ℝ) (p : Plane → Plane) :
    (extPair x χ (f, p)).1 = fun y => (openSquare 0 3).indicator (mulPair χ (f, p)).1 (y + x) := rfl

private theorem extPair_snd (x : Plane) (χ f : Plane → ℝ) (p : Plane → Plane) :
    (extPair x χ (f, p)).2 = fun y => (openSquare 0 3).indicator (mulPair χ (f, p)).2 (y + x) := rfl

private theorem isH1_extPair {χ f : Plane → ℝ} {p : Plane → Plane} (hχ : IsTest (openSquare 0 3) χ)
    (h : IsH1 (openSquare 0 3) f p) (x : Plane) (l : ℝ) :
    IsH1 (openSquare 0 l) (extPair x χ (f, p)).1 (extPair x χ (f, p)).2 := by
  have h4 := h.mul_cutoff (LocalSpace.isOpen_square 0 3) hχ
  have h5 := (Bg.H10Extend.proof _ univ (LocalSpace.isOpen_square 0 3) isOpen_univ
    (subset_univ _) _ _ h4).toIsH1
  have h6 := isH1_shift h5 x
  rw [extPair_fst, extPair_snd]
  exact Bg.H1Restrict.proof _ _ (LocalSpace.isOpen_square _ _) (subset_univ _) _ _ h6

private theorem extPair_ae {χ : Plane → ℝ} (x : Plane)
    {T : Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane)}
    (hT : ∀ g, T g =ᵐ[volume] fun x => χ x * g x) (f : Plane → ℝ) (p : Plane → Plane)
    (g : Lp ℝ 2 (volume : Measure Plane)) (hg : g =ᵐ[volume] (openSquare 0 3).indicator f) :
    shiftL2 x (T g) =ᵐ[volume] (extPair x χ (f, p)).1 := by
  rw [extPair_fst]
  refine (shiftL2_ae _ _).trans (ae_shift ?_ _)
  filter_upwards [hT g, hg] with y h4 h5
  rw [h4, h5]
  by_cases hy : y ∈ openSquare 0 3
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

theorem exists_extension : ∃ C : ℕ, ∀ ℓ : ℕ, 3 ≤ ℓ → ∀ x : Fin 2 → ℤ,
    ∃ J : SourceSpace →L[ℝ] LocalSpace ℓ, ‖J‖ ≤ C * (ℓ : ℝ) ^ C ∧
      ∀ u, (J u).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y => u.fn (y + latticePoint x) := by
  obtain ⟨C₁, h1⟩ := exists_funNorm_indicator_le
  obtain ⟨C₂, hC₂, h2⟩ := exists_funNorm_mulPair_le
  obtain ⟨χ, B, hχ, hχ1, hB⟩ := exists_cutoff
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hχ' : ContDiff ℝ 1 χ := hχ.contDiff.of_le (by exact_mod_cast le_top)
  obtain ⟨n, hn⟩ := exists_nat_ge (C₂ * B * C₁)
  refine ⟨max n C₁, fun ℓ hℓ x => ?_⟩
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨T, hT⟩ := exists_mulL2 hχ.continuous fun x => (hB x).1
  have hbd : C₁ * (ℓ : ℝ) ^ C₁ * (C₂ * B) ≤ (max n C₁ : ℕ) * (ℓ : ℝ) ^ max n C₁ := by
    have e1 : (C₂ * B * C₁ : ℝ) ≤ (max n C₁ : ℕ) := hn.trans (by exact_mod_cast le_max_left _ _)
    have e2 : (ℓ : ℝ) ^ C₁ ≤ (ℓ : ℝ) ^ max n C₁ :=
      pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    calc _ = C₂ * B * C₁ * (ℓ : ℝ) ^ C₁ := by ring
      _ ≤ _ := by gcongr
  refine Exists.elim (exists_operator (l := 3) (l' := ℓ) (by norm_num) (by linarith)
    (extPair (latticePoint x) χ) (fun f p h => isH1_extPair hχ h _ _)
    (C := C₁ * (ℓ : ℝ) ^ C₁ * (C₂ * B)) (by positivity) (fun f p h => ?_)
    ((shiftL2 (latticePoint x)).comp T)
    (fun f p _ g hg => ae_eq_restrict (extPair_ae _ hT f p g hg) _)) fun J hJ0 => ?_
  · rw [extPair_fst, extPair_snd]
    refine (funNorm_shift (by linarith) _ _ _).trans_le ((h1 0 (latticePoint x) 3 ℓ ℓ (by norm_num)
      (by linarith) h3 le_rfl _ _).trans ?_)
    rw [ENNReal.ofReal_mul (p := C₁ * (ℓ : ℝ) ^ C₁) (by positivity), mul_assoc]
    exact mul_le_mul_right (h2 χ B hχ' hB f p h) _
  · obtain ⟨hJ, hJf⟩ := hJ0
    refine ⟨J.comp SourceSpace.incl, ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun u => ?_, fun u => (hJf _).trans (ae_eq_restrict ?_ _)⟩
    · rw [← SourceSpace.norm_incl u]
      exact J.le_of_opNorm_le (hJ.trans hbd) _
    · refine (shiftL2_ae _ _).trans (ae_shift ?_ _)
      filter_upwards [hT (dataL2 (by norm_num) (SourceSpace.incl u)),
        dataL2_ae (by norm_num) (SourceSpace.incl u), source_fn_ae u] with y h4 h5 h6
      refine h4.trans ?_
      rw [h5, ← h6]
      by_cases hy : y ∈ openSquare 0 2
      · rw [hχ1 y hy, one_mul]
      · rw [SourceSpace.fn, indicator_of_notMem hy, mul_zero]

/-! ### Symmetries, (iv) -/

private theorem eLpNorm_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) {μ : Measure Plane} (f : Plane → Plane) :
    eLpNorm (fun y => O (f y)) 2 μ = eLpNorm f 2 μ := by
  have h := O.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff (f := f) (μ := μ)
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_congr_norm_ae (h.2 hf) hf (.of_forall fun x => O.norm_map _)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      eLpNorm_of_not_aestronglyMeasurable (f := fun y => O (f y)) fun h' => hf (h.1 h')]

private theorem negNorm_iso_le {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O) {l : ℝ} (hl : 0 < l)
    (p : Plane → Plane) :
    negNorm (1 / 10) 0 l (fun y => O.symm (p (O y))) ≤ negNorm (1 / 10) 0 l p := by
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun h1 => ?_
  have hOs := symm_isSquareSymm hO
  -- the test field `O Ψ (O⁻¹ ·)`
  have hm : MemLp (fun y => O (Ψ (O.symm y))) 2 (volume.restrict (openSquare 0 l)) := by
    have h2 := Spaces.memLp_comp_isometry O.symm hΨ
    rw [preimage_square_zero hOs] at h2
    exact O.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h2
  have hP : posNorm (1 / 10) 0 l (fun y => O (Ψ (O.symm y))) ≤ 1 := by
    have h3 : posNorm (1 / 10) 0 l (fun y => O (Ψ (O.symm y))) =
        posNorm (1 / 10) 0 l (fun y => O (Ψ y)) := posNorm_comp hOs hl _ fun y => O (Ψ y)
    have h4 (i : ℕ) (y : Plane) :
        cellMean 0 l i (fun y => O (Ψ y)) y = O (cellMean 0 l i Ψ y) := by
      simp only [cellMean, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hy : y ∈ cell 0 l i k
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        simp only [setAverage_eq]
        rw [map_smul]
        congr 1
        exact O.toContinuousLinearEquiv.integral_comp_comm Ψ
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]
    have h5 (f : Plane → Plane) : avgNorm 2 0 l (fun y => O (f y)) = avgNorm 2 0 l f :=
      eLpNorm_isometry O f
    rw [h3, posNorm, fracSq]
    simp only [h4, ← map_sub, h5]
    exact h1
  have e : ⨍ x in openSquare 0 l, ⟪O.symm (p (O x)), Ψ x⟫ =
      ⨍ x in openSquare 0 l, ⟪p x, O (Ψ (O.symm x))⟫ := by
    simp only [setAverage_eq]
    congr 1
    have h6 := Spaces.setIntegral_comp_isometry O (openSquare 0 l) fun x => ⟪p x, O (Ψ (O.symm x))⟫
    rw [preimage_square_zero hO] at h6
    rw [← h6]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [O.symm_apply_apply]
    rw [← O.inner_map_map, O.apply_symm_apply]
  rw [e]
  exact le_iSup_of_le _ (le_iSup_of_le hm (le_iSup_of_le hP le_rfl))

private theorem funNorm_iso_le {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O) {l : ℝ} (hl : 0 < l)
    (f : Plane → ℝ) (p : Plane → Plane) :
    funNorm (1 / 10) 0 l (fun y => f (O y)) (fun y => O.symm (p (O y))) ≤
      funNorm (1 / 10) 0 l f p := by
  rw [funNorm, funNorm, avgNorm_comp hO]
  gcongr
  exact negNorm_iso_le hO hl p

theorem exists_symmetry {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : IsSquareSymm O) {l : ℝ} (hl : 0 < l) :
    ∃ S : LocalSpace l →L[ℝ] LocalSpace l, (∀ w, ‖S w‖ ≤ ‖w‖) ∧
      ∀ w, (S w).fn =ᵐ[volume] w.fn ∘ O := by
  have hpre := preimage_square_zero hO l
  refine Exists.elim (exists_operator hl hl (isoPair O) (fun f p h => ?_) zero_le_one
    (fun f p h => ?_) (isoL2 O) (fun f p h g hg => ?_)) fun S h10 => ?_
  · have h1 := h.comp_isometry O
    rwa [hpre] at h1
  · rw [ENNReal.ofReal_one, one_mul]
    exact funNorm_iso_le hO hl f p
  · refine (ae_eq_restrict ((isoL2_ae O g).trans (ae_iso hg O)) _).trans ?_
    refine (ae_restrict_iff' (LocalSpace.isOpen_square _ _).measurableSet).2
      (.of_forall fun y hy => indicator_of_mem ?_ f)
    rw [← hpre] at hy
    exact hy
  · obtain ⟨h1, h2⟩ := h10
    refine ⟨S, fun w => by simpa using S.le_of_opNorm_le h1 w, fun w => ?_⟩
    refine fn_ae_of_restrict _ ((h2 w).trans (ae_eq_restrict ((isoL2_ae O _).trans
      (ae_iso (dataL2_ae hl w) O)) _)) fun x hx => fn_outside w fun h => hx ?_
    rw [← hpre]; exact h

end PlanarDrift.FlowSpace

namespace PlanarDrift

open FlowSpace in
theorem Flow.SpaceMaps.proof : Flow.SpaceMaps.Stmt := by
  obtain ⟨C₁, h1⟩ := exists_extension
  obtain ⟨C₂, h2⟩ := exists_product
  obtain ⟨C₃, h3⟩ := exists_restriction
  have hmono {c C : ℕ} (hc : c ≤ C) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
      c * (ℓ : ℝ) ^ c ≤ C * (ℓ : ℝ) ^ C := by
    have h : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have h' : (c : ℝ) ≤ C := by exact_mod_cast hc
    gcongr
  refine ⟨C₁ + C₂ + C₃, fun ℓ hℓ => ⟨fun x => ?_, fun χ B hχ hs hB => ?_, fun ℓ' x hx => ?_,
    fun O hO => ?_⟩⟩
  · obtain ⟨J, hJ, hJf⟩ := h1 ℓ hℓ x
    exact ⟨J, hJ.trans (hmono (by omega) hℓ), hJf⟩
  · obtain ⟨M, hM, hMf⟩ := h2 ℓ hℓ χ B hχ hs hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
    exact ⟨M, hM.trans (mul_le_mul_of_nonneg_right (hmono (by omega) hℓ) hB0), hMf⟩
  · obtain ⟨J, hJ, hJf⟩ := h3 ℓ ℓ' x hℓ hx
    have hℓ' : 3 ≤ ℓ' := by
      have h : (ℓ : ℝ) ≤ ℓ' := by linarith [norm_nonneg x]
      exact hℓ.trans (by exact_mod_cast h)
    exact ⟨J, hJ.trans (hmono (by omega) hℓ'), hJf⟩
  · have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    obtain ⟨S, hS, hSf⟩ := exists_symmetry hO hℓ0
    obtain ⟨S', hS', hSf'⟩ := exists_symmetry (symm_isSquareSymm hO) hℓ0
    refine ⟨S, fun w => le_antisymm (hS w) ?_, hSf⟩
    have h : S' (S w) = w := by
      refine eq_of_fn hℓ0 (ae_restrict_of_ae ?_)
      refine (hSf' _).trans ((O.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hSf w)).trans (.of_forall fun x => ?_))
      simp
    calc ‖w‖ = ‖S' (S w)‖ := by rw [h]
      _ ≤ ‖S w‖ := hS' _

end PlanarDrift
