module

public import PlanarDrift.Proofs.Good.RatiosA.Flux
public import PlanarDrift.Statements.Bg.Dirichlet
public import PlanarDrift.Proofs.Bg.Basic.Disk

/-! Target `Good.FluxH1` ("by approximation", §8.5): the condition (8.8) for test functions
in `H¹`. A smooth cutoff function with the same constant value near the smaller disk is subtracted;
the difference is in `H¹₀` of a smaller annulus, so that no mollification is needed. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace RatiosA

variable {V U K : Set Plane}

/-- A function in `H¹_loc(V)` is in `H¹` of the open sets with a compact closure in `V`. -/
theorem isH1_of_loc (hV : IsOpen V) {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc V f p)
    (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K) (hKV : K ⊆ V) : IsH1 U f p := by
  obtain ⟨χ, hχ, h1⟩ := Spaces.exists_isTest_one_nhds hK hV hKV
  have h2 := (isH10_cutoff hV h hχ).toIsH1.mono hU (hUK.trans hKV)
  refine h2.congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)
  · beta_reduce
    rw [(h1 x (hUK hx)).eq_of_nhds, one_mul]
  · have h5 : ∇ χ x = 0 := by rw [gradient, (h1 x (hUK hx)).fderiv_eq]; simp
    beta_reduce
    rw [(h1 x (hUK hx)).eq_of_nhds, h5, one_smul, smul_zero, add_zero]

/-- A field without divergence in `U`, tested with a function in `H¹₀(U)`. -/
theorem integral_eq_zero_of_isH10 (hU : IsOpen U) {F r : Plane → Plane} {w : Plane → ℝ}
    (hF : MemLp F 2 (volume.restrict U)) (h : ∀ φ, IsTest U φ → ∫ x in U, ⟪F x, ∇ φ x⟫ = 0)
    (hw : IsH10 U w r) : ∫ x in U, ⟪F x, r x⟫ = 0 := by
  have hf : ∀ G : Plane → Plane, flux (fun _ => 1) 0 G = G := fun G => by
    funext x; simp [flux]
  have h1 := Bg.WeakSolH10.proof U (fun _ => 1) 0 0 F 0 hU
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_zero, 1, one_pos, by simp⟩
    MemLp.zero MemLp.zero hF (fun φ hφ => by rw [hf, h φ hφ]; simp) w r hw
  rw [hf] at h1
  simpa using h1

end RatiosA

open RatiosA in
theorem Good.FluxH1.proof : Good.FluxH1.Stmt := by
  intro η b a dm dp s s' c w φ p q h0 hms hss hsp hbm hb hw hf hφ hc hv
  set A := annulus a dm dp with hA
  set A' := annulus a ((3 * dm + s) / 4) ((s' + dp) / 2) with hA'
  have hAo : IsOpen A := isOpen_annulus a dm dp
  have hAo' : IsOpen A' := isOpen_annulus a _ _
  have hK := isCompact_closedAnnulus a ((3 * dm + s) / 4) ((s' + dp) / 2)
  have hAK : A' ⊆ {x | (3 * dm + s) / 4 ≤ dist x a ∧ dist x a ≤ (s' + dp) / 2} :=
    fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hKA : {x | (3 * dm + s) / 4 ≤ dist x a ∧ dist x a ≤ (s' + dp) / 2} ⊆ A :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hAA : A' ⊆ A := hAK.trans hKA
  -- the cutoff function
  obtain ⟨χ, hχ, h1⟩ := Spaces.exists_isTest_one_nhds (isCompact_closedBall a ((dm + s) / 2))
    isOpen_ball (closedBall_subset_ball (show (dm + s) / 2 < s by linarith))
  have hχ1 : ∀ x, dist x a ≤ (dm + s) / 2 → χ x = 1 ∧ ∇ χ x = 0 := fun x hx =>
    ⟨(h1 x hx).eq_of_nhds, by rw [gradient, (h1 x hx).fderiv_eq]; simp⟩
  have hχA : IsFluxTest A χ := by
    refine ⟨hχ.contDiff, hχ.compact, fun x hx => ?_⟩
    have h2 : dist x a < s := hχ.support (closure_minimal (fun y hy => by
      by_contra hn
      refine hy ?_
      have : χ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
      rw [gradient, this.fderiv_eq]
      simp) (isClosed_tsupport χ) hx)
    refine ⟨?_, by linarith⟩
    by_contra hn
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    have h3 : ∀ᶠ y in 𝓝 x, dist y a < (dm + s) / 2 :=
      (continuous_id.dist continuous_const).continuousAt.eventually_lt_const
        (show dist x a < (dm + s) / 2 by linarith [not_lt.1 hn])
    exact h3.mono fun y hy => (hχ1 y hy.le).2
  -- the difference
  have hu : IsH1 (ball a dp) (φ - c • χ) (q - c • ∇ χ) :=
    hφ.sub ((IsTest.isH1 hχ (ball a dp) (ball_subset_ball (by linarith))).const_smul c)
  have hAb : A ⊆ ball a dp := fun x hx => hx.2
  have huA := hu.mono hAo hAb
  have hzero : ∀ x, x ∉ {x | (dm + s) / 2 ≤ dist x a ∧ dist x a ≤ s'} → (φ - c • χ) x = 0 := by
    intro x hx
    rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hx
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hx with h | h
    · rw [hc x (mem_ball.2 (by linarith)), (hχ1 x h.le).1, mul_one, sub_self]
    · rw [hv x h.le, hχ.eq_zero_of_notMem fun h' => by linarith [mem_ball.1 h'], mul_zero, sub_zero]
  have hu' : IsH10 A' (φ - c • χ) (q - c • ∇ χ) :=
    Bg.H10OfCompact.proof A' _ hAo' (isCompact_closedAnnulus a ((dm + s) / 2) s')
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) _ _ (huA.mono hAo' hAA) hzero
  -- the flux is square integrable in the smaller annulus
  have hw' := isH1_of_loc hAo hw.h1Loc hAo' hK hAK hKA
  have hF : MemLp (fun x => p x + (η * w x) • b x) 2 (volume.restrict A') := by
    refine hw'.gradMemLp.add ?_
    have h2 := hw'.memLp.const_mul η
    exact h2.of_le (h2.aestronglyMeasurable.smul hbm.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb x))
  have h3 : ∫ x in A', ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫ = 0 :=
    integral_eq_zero_of_isH10 hAo' hF (fun ψ hψ => by
      rw [setIntegral_fluxTest_mono hAo.measurableSet hAA hψ.isFluxTest]
      exact hw.eqn ψ (hψ.mono hAA)) hu'
  have hg0 : ∀ᵐ x ∂volume.restrict A, x ∉ A' → (q - c • ∇ χ) x = 0 := by
    filter_upwards [IsH1.grad_eq_zero_of_eq_zero hAo huA] with x hx hxA
    refine hx (hzero x fun h => hxA ⟨?_, ?_⟩) <;> linarith [h.1, h.2]
  have hind : (fun x => ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫) =ᵐ[volume.restrict A]
      A'.indicator fun x => ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫ := by
    filter_upwards [hg0] with x hx
    by_cases h : x ∈ A'
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h, inner_zero_right]
  have h4 : ∫ x in A, ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫ = 0 := by
    rw [integral_congr_ae hind, setIntegral_indicator hAo'.measurableSet,
      inter_eq_self_of_subset_right hAA, h3]
  have i4 : IntegrableOn (fun x => ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫) A := by
    refine Integrable.congr ?_ hind.symm
    rw [integrable_indicator_iff hAo'.measurableSet, IntegrableOn,
      Measure.restrict_restrict_of_subset hAA]
    exact DirichletAux.integrable_inner hF hu'.gradMemLp
  have h5 := hf χ hχA
  have i5 := (hw.integrableOn hAo hbm hb hχA).const_mul c
  have e : (fun x => ⟪p x + (η * w x) • b x, q x⟫) = fun x =>
      ⟪p x + (η * w x) • b x, (q - c • ∇ χ) x⟫ + c * ⟪p x + (η * w x) • b x, ∇ χ x⟫ := by
    funext x
    rw [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right, sub_add_cancel]
  rw [e, integral_add i4 i5, h4, integral_const_mul, h5, mul_zero, add_zero]

end PlanarDrift
