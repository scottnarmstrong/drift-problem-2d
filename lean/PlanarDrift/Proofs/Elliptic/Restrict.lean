module

public import PlanarDrift.Proofs.Bg.Spaces.Local
public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Elliptic.NormsGrid
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Restriction to a smaller square: inclusions of squares, and the norms of `Defs/Norms.lean`, the
Hölder norm and the energy in a square contained in another one. For the norms of order `s` and `-s`
this is `TK.GridChange`, and for the excess `TK.SquaresCover`, which are hypotheses here. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Norms

open Spaces

variable {E : Type*} [NormedAddCommGroup E] {z z' : Plane} {l l' : ℝ}

/-! ### Squares -/

lemma closure_square_subset (z : Plane) (h : l' < l) :
    closure (openSquare z l') ⊆ openSquare z l := by
  have hc : IsClosed {x : Plane | ∀ i, |x i - z i| ≤ l' / 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have h1 : openSquare z l' ⊆ {x : Plane | ∀ i, |x i - z i| ≤ l' / 2} := fun x hx i => (hx i).le
  exact (closure_minimal h1 hc).trans fun x hx i => (hx i).trans_lt (by linarith)

/-- A square of side `b` whose centre is in the concentric square of side `a ≤ l - b`. -/
lemma square_subset_of_mem {x : Plane} {a b : ℝ} (hx : x ∈ openSquare z a) (h : a + b ≤ l) :
    openSquare x b ⊆ openSquare z l := fun y hy i => by
  have := abs_add_le (y i - x i) (x i - z i)
  rw [sub_add_sub_cancel] at this
  linarith [hx i, hy i]

lemma volume_openSquare (z : Plane) (hl : 0 ≤ l) :
    volume (openSquare z l) = ENNReal.ofReal (l ^ 2) := by
  have e : openSquare z l = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (univ.pi fun i => Ioo (z i - l / 2) (z i + l / 2)) := by
    ext x
    simp only [openSquare, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff,
      mem_Ioo, abs_lt]
    refine forall_congr' fun i => ?_
    change _ ↔ z i - l / 2 < x i ∧ x i < z i + l / 2
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ioo, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-! ### Norms without a fractional part -/

lemma squareMeasure_le (hl : 0 < l) (hl' : 0 < l') (h : openSquare z' l' ⊆ openSquare z l) :
    squareMeasure z' l' ≤ ENNReal.ofReal ((l / l') ^ 2) • squareMeasure z l := by
  rw [squareMeasure, squareMeasure, smul_smul, volume_openSquare z hl.le,
    volume_openSquare z' hl'.le]
  have : ENNReal.ofReal ((l / l') ^ 2) * (ENNReal.ofReal (l ^ 2))⁻¹ =
      (ENNReal.ofReal (l' ^ 2))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [this]
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply]
  exact mul_le_mul_right (Measure.restrict_mono h le_rfl s) _

lemma avgNorm_restrict (hl : 0 < l) (hl' : 0 < l') (h : openSquare z' l' ⊆ openSquare z l)
    (f : Plane → E) : avgNorm 2 z' l' f ≤ ENNReal.ofReal (l / l') * avgNorm 2 z l f := by
  refine (eLpNorm_mono_measure f (squareMeasure_le hl hl' h)).trans ?_
  refine (eLpNorm_smul_measure_le _ f 2 _).trans (le_of_eq ?_)
  rw [smul_eq_mul, avgNorm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma avgNorm_top_le {M : ℝ} {f : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l)))
    (h : ∀ x ∈ openSquare z l, ‖f x‖ ≤ M) : avgNorm ∞ z l f ≤ ENNReal.ofReal M := by
  have hf' : AEStronglyMeasurable f (squareMeasure z l) := hf.smul_measure _
  rw [avgNorm, eLpNorm_exponent_top hf']
  exact eLpNormEssSup_le_of_ae_bound (ae_squareMeasure
    (ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet h))

/-- For a continuous function the essential supremum is the supremum. -/
theorem abs_le_of_avgNorm_top {M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {f : Plane → ℝ}
    (hf : ContinuousOn f (openSquare z l)) (h : avgNorm ∞ z l f ≤ ENNReal.ofReal M) :
    ∀ x ∈ openSquare z l, |f x| ≤ M := by
  have hac : volume.restrict (openSquare z l) ≪ squareMeasure z l :=
    Measure.absolutelyContinuous_of_le_smul (c := volume (openSquare z l)) (by
      rw [squareMeasure, smul_smul, ENNReal.mul_inv_cancel (Spaces.volume_openSquare_ne_zero _ hl)
        (Spaces.volume_openSquare_ne_top z l), one_smul])
  have hae : ∀ᵐ x ∂volume.restrict (openSquare z l), |f x| ≤ M := by
    refine hac.ae_le ?_
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := squareMeasure z l)] with x hx
    have := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans h)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at this
  by_contra! hc
  obtain ⟨x, hx, hxM⟩ := hc
  have hopen : IsOpen (openSquare z l ∩ (fun y => |f y|) ⁻¹' Ioi M) :=
    hf.abs.isOpen_inter_preimage (isOpen_openSquare z l) isOpen_Ioi
  have hpos := hopen.measure_pos volume ⟨x, hx, hxM⟩
  rw [ae_restrict_iff' (isOpen_openSquare z l).measurableSet, ae_iff] at hae
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) hae)
  simp only [mem_ofPred_eq, Classical.not_imp, not_le]
  exact ⟨hy.1, hy.2⟩

lemma holderNorm_restrict {α : ℝ} (hα : 0 ≤ α) (hl' : 0 ≤ l') (hll : l' ≤ l)
    (h : openSquare z' l' ⊆ openSquare z l) (f : Plane → E) :
    holderNorm α z' l' f ≤ holderNorm α z l f := by
  rw [holderNorm, holderNorm]
  refine add_le_add (biSup_mono fun x hx => h hx) (mul_le_mul' ?_ ?_)
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hl' hll hα)
  · refine (biSup_mono fun x hx => h hx).trans (iSup₂_mono fun x _ => biSup_mono fun y hy => h hy)

lemma energyNorm_mono {V : Set Plane} {ρ k : Plane → ℝ} (hc : IsCoeff (openSquare z l) ρ k)
    {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (h : V ⊆ openSquare z l) : energyNorm V ρ p ≤ energyNorm (openSquare z l) ρ p := by
  refine Real.sqrt_le_sqrt (setIntegral_mono_set ?_ ?_ (Eventually.of_forall h))
  · exact (integrable_inner (hc.memLp_flux hp) hp).congr
      (Eventually.of_forall fun x => DirichletAux.inner_flux_self p x)
  · obtain ⟨M, hM, hb⟩ := hc.bounds
    filter_upwards [hb] with x hx
    have : 0 ≤ ρ x := (inv_pos.2 hM).le.trans hx.1
    simp only [Pi.zero_apply]; positivity

/-! ### Solutions -/

/-- A solution in a square is a solution in a smaller one. -/
lemma weakSol_restrict {z : Plane} {l l' : ℝ} (hll : l' ≤ l) {ρ k q : Plane → ℝ}
    {g p : Plane → Plane} (h : IsWeakSol (openSquare z l) ρ k g q p) :
    IsWeakSol (openSquare z l') ρ k g q p := fun φ hφ => by
  have hsub := Hoelder.openSquare_mono z hll
  have hm := (isOpen_openSquare z l).measurableSet
  have h0 : ∀ x ∈ openSquare z l \ openSquare z l', φ x = 0 ∧ ∇ φ x = 0 := fun x hx => by
    refine ⟨image_eq_zero_of_notMem_tsupport fun hs => hx.2 (hφ.support hs), ?_⟩
    rw [gradient, hφ.fderiv_eq_zero_of_notMem hx.2, map_zero]
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hsub fun x hx => by simp [(h0 x hx).2],
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hsub fun x hx => by simp [h0 x hx]]
  exact h φ (hφ.mono hsub)

/-- A norm with a finite bound is finite. -/
lemma ne_top_of_mul_le {a M : ℝ} (ha : 0 < a) {N : ℝ≥0∞}
    (h : ENNReal.ofReal a * N ≤ ENNReal.ofReal M) : N ≠ ∞ := fun hN => by
  rw [hN, ENNReal.mul_top (by simpa using ha)] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h)

/-! ### Fractional norms -/

/-- The restriction to a square of a comparable side, from `TK.GridChange`. -/
theorem restrict_norms (h : TK.GridChange.Stmt) {s m : ℝ} (hs : 0 < s) (hs' : s < 1 / 2)
    (hm : 1 ≤ m) : ∃ C : ℝ, m ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (z z' : Plane) (l l' : ℝ), 0 < l' → l' ≤ l → l ≤ m * l' →
      openSquare z' l' ⊆ openSquare z l → ∀ Ψ : Plane → E,
      posNorm s z' l' Ψ ≤ ENNReal.ofReal C * posNorm s z l Ψ ∧
      negNorm s z' l' Ψ ≤ ENNReal.ofReal C * negNorm s z l Ψ := by
  obtain ⟨C, _, h⟩ := h s m hs hs' hm
  refine ⟨max C m, le_max_right _ _, ?_⟩
  intro E _ _ _ z z' l l' hl' hll hlm hsub Ψ
  have hl : 0 < l := hl'.trans_le hll
  have hae : Ψ =ᵐ[volume.restrict (openSquare z' l')] (openSquare z l).indicator Ψ :=
    (ae_restrict_of_forall_mem (isOpen_openSquare z' l').measurableSet
      fun x hx => (indicator_of_mem (hsub hx) Ψ).symm)
  have h' := h E z z' l l' hl hl' hlm (hll.trans (le_mul_of_one_le_left hl.le hm)) Ψ
  have hC : ENNReal.ofReal C ≤ ENNReal.ofReal (max C m) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  rw [posNorm_congr hl' s hae, negNorm_congr s hae]
  exact ⟨h'.1.trans (mul_le_mul_left hC _), h'.2.trans (mul_le_mul_left hC _)⟩

/-- The same for the norm of order `1 - s` of a function. -/
theorem restrict_funNorm (h : TK.GridChange.Stmt) {s m : ℝ} (hs : 0 < s) (hs' : s < 1 / 2)
    (hm : 1 ≤ m) : ∃ C : ℝ, m ≤ C ∧ ∀ (z z' : Plane) (l l' : ℝ), 0 < l' → l' ≤ l → l ≤ m * l' →
      openSquare z' l' ⊆ openSquare z l → ∀ (f : Plane → ℝ) (p : Plane → Plane),
      funNorm s z' l' f p ≤ ENNReal.ofReal C * funNorm s z l f p := by
  obtain ⟨C, hCm, h⟩ := restrict_norms h hs hs' hm
  refine ⟨C, hCm, fun z z' l l' hl' hll hlm hsub f p => ?_⟩
  have hl : 0 < l := hl'.trans_le hll
  rw [funNorm, funNorm, mul_add]
  refine add_le_add ((avgNorm_restrict hl hl' hsub f).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (((div_le_iff₀ hl').2 hlm).trans hCm)) _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hll) (h Plane z z' l l' hl' hll hlm hsub p).2

/-- The excess of a square contained in a square of a comparable side, from `TK.SquaresCover`. -/
theorem restrict_excess (h : TK.SquaresCover.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (z z' : Plane) (l l' σ E : ℝ) (ρ k : Plane → ℝ), 0 < l' → l ≤ 2 * l' → 0 < σ → 0 ≤ E →
      openSquare z' l' ⊆ openSquare z l → 0 < l → IsCoeff (openSquare z l) ρ k →
      excess z l ρ k σ ≤ ENNReal.ofReal E → excess z' l' ρ k σ ≤ ENNReal.ofReal (C * E) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C * 2, by positivity, ?_⟩
  intro z z' l l' σ E ρ k hl' hll hσ hE hsub hl hc hex
  refine (h z' l' l σ E ρ k {z} hl' hl hσ (hc.mono hsub) (by simp) ?_ (by simpa using hex)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · simp [sdiff_eq_empty.2 hsub]
  · have h1 : max 1 (l / l') ≤ 2 := max_le one_le_two ((div_le_iff₀ hl').2 hll)
    have h2 : max 1 (l / l') ^ (1 / 96 : ℝ) ≤ 2 :=
      (Real.rpow_le_self_of_one_le (le_max_left _ _) (by norm_num)).trans h1
    calc C * E * max 1 (l / l') ^ (1 / 96 : ℝ) ≤ C * E * 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * 2 * E := by ring

end PlanarDrift.Norms
