module

public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Density.Suprema.Harnack
import PlanarDrift.Proofs.Model.Continuity.Ascoli
import PlanarDrift.Proofs.Model.Continuity.Gradients
import PlanarDrift.Proofs.Model.Continuity.Modulus
public import PlanarDrift.Proofs.Process.Particle.Generator

/-! Target `Model.PositiveCompact` (`u.model.compact`, §4.3, §4.4, §9.2,
§9.3): the normalized positive solutions of `𝓛* w = 0` in a connected open set are compact,
also for varying drifts. Harnack's inequality bounds them on compact sets, `exists_modulus_square`
gives a common modulus of continuity, `exists_subseq_locallyUniform` a subsequence, and
`exists_limit` the equation for the limit. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ModelCont

private theorem support_grad (φ : Plane → ℝ) : Function.support (∇ φ) ⊆ tsupport φ := fun x hx =>
  support_fderiv_subset ℝ (f := φ) fun h => hx (by simp [gradient, h])

/-- The common modulus of continuity at a point. -/
private theorem positive_modulus {V : Set Plane} {η : ℝ} (hV : IsOpen V) (hη : 0 ≤ η)
    {bs : ℕ → Plane → Plane} (hbs : ∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1)
    {w : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane} (hw : ∀ n, IsAdjointSol η (bs n) V (w n) (p n))
    (hbd : ∀ K, IsCompact K → K ⊆ V → ∃ C : ℝ, ∀ n, ∀ x ∈ K, |w n x| ≤ C) {x : Plane}
    (hx : x ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n, ∀ y, dist y x < δ → |w n y - w n x| < ε := by
  obtain ⟨l, hl, -, hlV⟩ := exists_square hV hx
  obtain ⟨C, hC⟩ := hbd _ (Spaces.isBounded_openSquare x l).isCompact_closure hlV
  have hfin : IsFiniteMeasure (volume.restrict (openSquare x l)) :=
    Spaces.isFiniteMeasure_openSquare x l
  have hS := (Spaces.isOpen_openSquare x l).measurableSet
  obtain ⟨δ, hδ, H⟩ := exists_modulus_square hV hl hlV η
    (max √(∫ _ in openSquare x l, C ^ 2) 0) hε
  refine ⟨δ, hδ, fun n => H (fun y => η • bs n y) 0 (p n) (w n) 0
    ((hbs n).1.const_smul η).aestronglyMeasurable aestronglyMeasurable_zero
    (.of_forall fun y => ⟨?_, by simpa using hη⟩) (hw n).h1Loc (hw n).continuousOn
    (fun _ _ _ => MemLp.zero) (fun φ hφ => ?_) ((Real.sqrt_le_sqrt ?_).trans (le_max_left _ _))
    (by simp)⟩
  · rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη ((hbs n).2 y)
  · have h1 := (hw n).eqn φ hφ
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, integral_zero]
    rw [← h1]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_smul, mul_comm (w n y)]
  · refine setIntegral_mono_on ((hw n).h1Loc x l hlV).memLp.integrable_sq (integrable_const _) hS
      fun y hy => ?_
    rw [← sq_abs]
    gcongr
    exact hC n y (subset_closure hy)

end ModelCont

open ModelCont

theorem Model.PositiveCompact.proof : Model.PositiveCompact.Stmt := by
  intro η V x₀ hη hV hVc hx₀ bs b hbs _ _ hlim sols hsols w hw
  have hsol (n : ℕ) : ∃ p, IsAdjointSol η (bs n) V (w n) p := by
    rcases hsols with rfl | rfl
    · exact (hw n).1.1
    · obtain ⟨p, h, -⟩ := (hw n).1.1
      exact ⟨p, h⟩
  have hpos (n : ℕ) : ∀ x ∈ V, 0 < w n x := by
    rcases hsols with rfl | rfl
    · exact (hw n).1.2
    · exact (hw n).1.2
  -- Harnack's inequality
  have hH (K : Set Plane) (hK : IsCompact K) (hKV : K ⊆ V) :
      ∃ C : ℝ, ∀ n, ∀ x ∈ K, w n x ≤ C ∧ 1 ≤ C * w n x := by
    obtain ⟨C, hC⟩ := Density.SmallHarnack.proof.2.1 η V (insert x₀ K) hη hV hVc (hK.insert x₀)
      (insert_subset hx₀ hKV)
    refine ⟨C, fun n x hx => ?_⟩
    have h1 := hC (bs n) (hbs n).1 (hbs n).2 (w n) ⟨hsol n, hpos n⟩
    have h2 := h1 x (mem_insert_of_mem _ hx) x₀ (mem_insert _ _)
    have h3 := h1 x₀ (mem_insert _ _) x (mem_insert_of_mem _ hx)
    rw [(hw n).2] at h2 h3
    exact ⟨by simpa using h2, h3⟩
  have hbd (K : Set Plane) (hK : IsCompact K) (hKV : K ⊆ V) :
      ∃ C : ℝ, ∀ n, ∀ x ∈ K, |w n x| ≤ C := by
    obtain ⟨C, hC⟩ := hH K hK hKV
    exact ⟨C, fun n x hx => by rw [abs_of_pos (hpos n x (hKV hx))]; exact (hC n x hx).1⟩
  choose p₁ hp₁ using hsol
  obtain ⟨w₀, k, hk, hloc⟩ := exists_subseq_locallyUniform (V := V) (w := w)
    (fun x hx => (hbd {x} isCompact_singleton (singleton_subset_iff.2 hx)).imp
      fun C hC n => hC n x rfl)
    fun x hx ε hε => positive_modulus hV hη hbs hp₁ hbd hx hε
  have hpt (x : Plane) (hx : x ∈ V) : Tendsto (fun n => w (k n) x) atTop (𝓝 (w₀ x)) :=
    hloc.tendsto_at hx
  have hc : ContinuousOn w₀ V :=
    hloc.continuousOn (Eventually.of_forall fun n => (hp₁ (k n)).continuousOn).frequently
  have h1 : w₀ x₀ = 1 :=
    tendsto_nhds_unique (hpt x₀ hx₀) (by simpa only [(hw _).2] using tendsto_const_nhds)
  have h0 (x : Plane) (hx : x ∈ V) : 0 < w₀ x := by
    obtain ⟨C, hC⟩ := hH {x} isCompact_singleton (singleton_subset_iff.2 hx)
    have h2 : 1 ≤ C * w₀ x :=
      ge_of_tendsto ((hpt x hx).const_mul C) (.of_forall fun n => (hC (k n) x rfl).2)
    have h3 : 0 ≤ w₀ x := ge_of_tendsto (hpt x hx) (.of_forall fun n => (hpos (k n) x hx).le)
    refine h3.lt_of_ne fun h => ?_
    rw [← h, mul_zero] at h2
    linarith
  have hlim' : ∀ᵐ x ∂volume.restrict V, Tendsto (fun n => bs (k n) x) atTop (𝓝 (b x)) :=
    hlim.mono fun x hx => hx.comp hk.tendsto_atTop
  -- the equation for the limit, with any choice of the gradients
  have key (p : ℕ → Plane → Plane) (hp : ∀ n, IsAdjointSol η (bs n) V (w n) (p n)) :
      ∃ p₀, IsAdjointSol η b V w₀ p₀ ∧ ∀ Φ : Plane → Plane, Continuous Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ V → (∀ n, ∫ x in V, ⟪p n x + (η * w n x) • bs n x, Φ x⟫ = 0) →
        ∫ x in V, ⟪p₀ x + (η * w₀ x) • b x, Φ x⟫ = 0 := by
    obtain ⟨p₀, hp₀, H⟩ := exists_limit hV (fun n => hbs (k n)) hlim' (fun n => hp (k n)) hpt hc
      fun K hK hKV => (hbd K hK hKV).imp fun C hC n => hC (k n)
    have H' (Φ : Plane → Plane) (h2 : Continuous Φ) (h3 : HasCompactSupport Φ)
        (h4 : tsupport Φ ⊆ V) (h5 : ∀ n, ∫ x in V, ⟪p n x + (η * w n x) • bs n x, Φ x⟫ = 0) :
        ∫ x in V, ⟪p₀ x + (η * w₀ x) • b x, Φ x⟫ = 0 :=
      tendsto_nhds_unique (H Φ h2 h3 h4) (by simpa only [h5] using tendsto_const_nhds)
    exact ⟨p₀, ⟨hc, hp₀, fun φ hφ => H' _ (Particle.continuous_gradient hφ.contDiff)
      (hφ.compact.mono' (support_grad φ))
      ((closure_minimal (support_grad φ) (isClosed_tsupport φ)).trans hφ.support)
      fun n => (hp n).eqn φ hφ⟩, H'⟩
  refine ⟨w₀, ?_, h1, k, hk, hloc⟩
  rcases hsols with rfl | rfl
  · obtain ⟨p₀, h2, -⟩ := key p₁ hp₁
    exact ⟨⟨p₀, h2⟩, h0⟩
  · choose p hp hpf using fun n => (hw n).1.1
    obtain ⟨p₀, h2, h3⟩ := key p hp
    exact ⟨⟨p₀, h2, fun φ hφ => h3 _ (Particle.continuous_gradient hφ.contDiff)
      (hφ.compact.mono' (support_grad φ)) hφ.support fun n => hpf n φ hφ⟩, h0⟩

end PlanarDrift
