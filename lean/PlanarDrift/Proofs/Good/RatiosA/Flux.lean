module

public import PlanarDrift.Proofs.Good.RatiosA.Local
public import PlanarDrift.Proofs.Closing.Background
import PlanarDrift.Proofs.Elliptic.Lines.Local

/-! Target `Good.QuotientFlux` ((8.9), §8.5): (3.4) times `ζ = w/ρ` gives
`∇w + η w 𝐛 = 𝐚ᵗ∇ζ + ζ𝐞 - J∇(kζ)`, and the last term is orthogonal to `∇φ`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace RatiosA

variable {V : Set Plane} {ρ k w : Plane → ℝ} {e q p b : Plane → Plane} {r η : ℝ}

/-- In a square, the quotient is bounded. -/
theorem exists_bound_square {f : Plane → ℝ} (hf : ContinuousOn f V) {z : Plane} {l : ℝ}
    (hz : closure (openSquare z l) ⊆ V) :
    ∃ M, ∀ᵐ x ∂volume.restrict (openSquare z l), ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (Lines.isCompact_closure_square z l).exists_bound_of_continuousOn (hf.mono hz)
  exact ⟨M, ae_restrict_of_forall_mem (Spaces.isOpen_openSquare z l).measurableSet
    fun x hx => hM x (subset_closure hx)⟩

/-- The product of two bounded functions in `H¹`. -/
theorem isH1_mul_bounded {U : Set Plane} (hU : IsOpen U) {u v : Plane → ℝ} {p q : Plane → Plane}
    (hu : IsH1 U u p) (hv : IsH1 U v q) {A B : ℝ} (hA : ∀ᵐ x ∂volume.restrict U, ‖u x‖ ≤ A)
    (hB : ∀ᵐ x ∂volume.restrict U, ‖v x‖ ≤ B) :
    IsH1 U (fun x => u x * v x) (fun x => u x • q x + v x • p x) := by
  have hu' := memLp_top_of_bound hu.memLp.aestronglyMeasurable A hA
  have hv' := memLp_top_of_bound hv.memLp.aestronglyMeasurable B hB
  have h1 : MemLp (fun x => u x • q x) 2 (volume.restrict U) := hu'.smul (r := 2) hv.gradMemLp
  have h2 : MemLp (fun x => v x • p x) 2 (volume.restrict U) := hv'.smul (r := 2) hu.gradMemLp
  exact (Bg.H1Mul.proof U hU u v p q hu hv).2
    ((hv.memLp.mul (r := 2) hu').ae_eq (.of_forall fun _ => mul_comm _ _)) (h1.add h2)

/-- (3.4) times the quotient, §8.5. -/
theorem flux_identity (hV : IsOpen V) (hg : IsLocalGauge V r (fun y => η • b y) ρ k e)
    (hw : IsAdjointSol η b V w p) (hq : IsH1Loc V (fun x => w x / ρ x) q) :
    ∃ F : Plane → Plane, IsH1Loc V (fun x => k x * (w x / ρ x)) F ∧
      ∀ᵐ x ∂volume.restrict V, p x + (η * w x) • b x =
        flux ρ (-k) q x + (w x / ρ x) • e x - rot (F x) := by
  obtain ⟨Dρ, Dk, hρ, hk, hcur⟩ := hg.current
  have hζ : ContinuousOn (fun x => w x / ρ x) V :=
    hw.continuousOn.div (hg.continuousOn hV) fun x hx => (hg.pos hV hx).ne'
  obtain ⟨M, hM, hbd⟩ := hg.isCoeff.bounds
  have hsq : ∀ z l, closure (openSquare z l) ⊆ V → openSquare z l ⊆ V := fun z l h =>
    subset_closure.trans h
  refine ⟨fun x => k x • q x + (w x / ρ x) • Dk x, fun z l h => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_bound_square hζ h
    have hQ := Spaces.isOpen_openSquare z l
    refine isH1_mul_bounded hQ (hk.mono hQ (hsq z l h)) (hq z l h) (A := M) ?_ hB
    exact Eventually.mono (ae_mono (Measure.restrict_mono (hsq z l h) le_rfl) hbd)
      fun x hx => hx.2.2
  · refine ae_of_squares hV fun z l h => ?_
    have hQ := Spaces.isOpen_openSquare z l
    have hm := Measure.restrict_mono (hsq z l h) (le_refl (volume : Measure Plane))
    obtain ⟨B, hB⟩ := exists_bound_square hζ h
    have h1 := isH1_mul_bounded hQ (hρ.mono hQ (hsq z l h)) (hq z l h) (A := M)
      (Eventually.mono (ae_mono hm hbd) fun x hx => by
        rw [Real.norm_of_nonneg ((inv_pos.2 hM).le.trans hx.1)]; exact hx.2.1) hB
    have h2 : (fun x => ρ x * (w x / ρ x)) =ᵐ[volume.restrict (openSquare z l)] w :=
      ae_restrict_of_forall_mem hQ.measurableSet fun x hx =>
        mul_div_cancel₀ _ (hg.pos hV (hsq z l h hx)).ne'
    have h3 := IsH1.grad_unique hQ (hw.h1Loc z l h) (h1.congr_ae h2 .rfl)
    filter_upwards [h3, h2, ae_mono hm hcur] with x hx h2x hcx
    have e1 : (η * w x) • b x = (w x / ρ x) • (ρ x • η • b x) := by
      rw [smul_smul, smul_smul]
      congr 1
      linear_combination (-η) * h2x
    rw [e1, hcx, hx, flux, Spaces.rot_add, Spaces.rot_smul, Spaces.rot_smul]
    simp only [Pi.neg_apply]
    module

theorem isCompact_tsupport_gradient {φ : Plane → ℝ} (hφ : IsFluxTest V φ) :
    IsCompact (tsupport (∇ φ)) :=
  hφ.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
    by_contra hn
    refine hx ?_
    have : φ =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
    rw [gradient, this.fderiv_eq]
    simp) (isClosed_tsupport φ))

theorem isH1_fluxTest (hV : IsOpen V) {φ : Plane → ℝ} (hφ : IsFluxTest V φ) : IsH1 V φ (∇ φ) :=
  (IsTest.isH1 (U := univ) ⟨hφ.contDiff, hφ.compact, subset_univ _⟩ univ subset_rfl).mono hV
    (subset_univ _)

/-- `J∇f` is orthogonal to `∇φ` for `f ∈ H¹_loc(V)` and the functions `φ` of (8.8). -/
theorem integral_rot_fluxTest (hV : IsOpen V) {f φ : Plane → ℝ} {F : Plane → Plane}
    (hf : IsH1Loc V f F) (hφ : IsFluxTest V φ) :
    Integrable (fun x => ⟪rot (F x), ∇ φ x⟫) (volume.restrict V) ∧
      ∫ x in V, ⟪rot (F x), ∇ φ x⟫ = 0 := by
  obtain ⟨χ, hχ, h1⟩ := Spaces.exists_isTest_one_nhds (isCompact_tsupport_gradient hφ) hV
    hφ.support
  have h2 := isH10_cutoff hV hf hχ
  have h3 := isH1_fluxTest hV hφ
  have e : (fun x => ⟪rot (F x), ∇ φ x⟫) =
      fun x => -⟪rot (∇ φ x), χ x • F x + f x • ∇ χ x⟫ := by
    funext x
    by_cases hx : x ∈ tsupport (∇ φ)
    · have h4 := h1 x hx
      have h5 : ∇ χ x = 0 := by rw [gradient, h4.fderiv_eq]; simp
      rw [h4.eq_of_nhds, h5, smul_zero, add_zero, one_smul, Spaces.inner_rot_comm]
    · rw [image_eq_zero_of_notMem_tsupport hx, Spaces.rot_zero, inner_zero_left, inner_zero_right,
        neg_zero]
  rw [e]
  refine ⟨(DirichletAux.integrable_inner (Spaces.memLp_rot h3.gradMemLp) h2.gradMemLp).neg, ?_⟩
  rw [integral_neg, Bg.ConstantSkew.proof V hV φ _ _ _ h3 h2, neg_zero]

end RatiosA

open RatiosA in
theorem Good.QuotientFlux.proof : Good.QuotientFlux.Stmt := by
  rintro V η b ρ k e r hV hbm hb hr hg w ⟨⟨p, hp, hf⟩, -⟩ q hq φ hφ
  obtain ⟨F, hF, h1⟩ := flux_identity hV hg hp hq
  obtain ⟨h2, h3⟩ := integral_rot_fluxTest hV hF hφ
  have h4 := hf φ hφ
  have h5 := hp.integrableOn hV hbm hb hφ
  have h6 := integral_add h5 h2
  rw [h4, h3, add_zero] at h6
  rw [← h6]
  refine integral_congr_ae (h1.mono fun x hx => ?_)
  simp only
  rw [hx, ← inner_add_left, sub_add_cancel]

end PlanarDrift
