module

public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Good.AssemblyHarnack
public import PlanarDrift.Statements.Elliptic.Harmonic

/-! Section 8, tools for `Good.Ring` (§8.5): the quotient `f(x) = w(a+sx)/ρ(a+sx)` of a
positive solution in units of `s`, in a gauged square of side `4Ns`. Harnack's inequality in compact
sets, and harmonic approximation in small squares (Proposition 6.9). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.RatiosB

/-- The Laplacian in other units; no regularity is needed. -/
theorem laplacian_affine (g : Plane → ℝ) (a : Plane) (s : ℝ) (x : Plane) :
    Δ (fun x => g (a + s • x)) x = s ^ 2 * Δ g (a + s • x) := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Plane → F),
      (fderiv ℝ fun x => g (a + s • x)) = fun x => s • fderiv ℝ g (a + s • x) := by
    intro F _ _ g
    funext x
    have h1 := fderiv_comp_smul (𝕜 := ℝ) (f := fun y => g (a + y)) (x := x) s
    rw [fderiv_comp_add_left] at h1
    exact h1
  have e : ∀ (g : Plane → ℝ) (y : Plane), Δ g y = ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro g y
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [iteratedFDeriv_two_apply]
  have h2 : fderiv ℝ (fderiv ℝ fun x => g (a + s • x)) x =
      s ^ 2 • fderiv ℝ (fderiv ℝ g) (a + s • x) := by
    have h3 := congrFun (key fun y => s • fderiv ℝ g y) x
    rw [key g, h3, sq, mul_smul]
    congr 1
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have := invertibleOfNonzero hs
      exact fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := fderiv ℝ g) s
  rw [e, e, h2, Finset.mul_sum]
  rfl

theorem norm_lt_of_mem_openSquare {x y : Plane} {l : ℝ} (h : y ∈ openSquare x l) : ‖y - x‖ < l := by
  have h0 := h 0
  have h1 := h 1
  have hl : 0 < l := by linarith [(abs_nonneg _).trans_lt h0]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hl]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [abs_lt] at h0 h1
  nlinarith

/-- Harmonic approximation of a bounded quotient in a gauged square, from p.TK.harmonic. -/
theorem exists_harmonic (hT : TK.Harmonic.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane)
    (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (L M : ℝ),
    IsGaugedSquare η b ρ k e σ r δ z (3 * L) → δ ≤ 1 → 0 ≤ M →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH1Loc (openSquare z (3 * L)) ζ p →
      IsQuotientSol (openSquare z (3 * L)) ρ k e 0 0 0 ζ p →
      ContinuousOn ζ (openSquare z (3 * L)) → (∀ x ∈ openSquare z (3 * L), |ζ x| ≤ M) →
      ∃ g : Plane → ℝ, ContDiffOn ℝ 2 g (openSquare z (2 * L)) ∧
        (∀ x ∈ openSquare z (2 * L), Δ g x = 0) ∧
        ∀ x ∈ openSquare z (2 * L), |ζ x - g x| ≤ C * (δ * M) := by
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨C, hC, fun η b ρ k e σ r δ z L M hg hδ hM ζ p hp hs hc hb => ?_⟩
  have h3L := hg.side_pos
  have hL : 0 < L := by linarith
  have hδ0 := hg.delta_pos
  have hexc : excess z (3 * L) ρ (-k) σ ≤ ENNReal.ofReal δ := by
    have := hg.excess z (3 * L) h3L subset_rfl
    rwa [div_self h3L.ne', Real.one_rpow, mul_one, ← Coarse.excess_neg] at this
  have hres : ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal δ := by
    refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) hg.residual
    nlinarith [mul_nonneg (sq_nonneg (r / (3 * L))) h3L.le]
  have hsub : openSquare z (2 * L) ⊆ openSquare z (3 * L) := openSquare_mono z (by linarith)
  have hA : avgNorm 2 z (3 * L) ζ ≤ ENNReal.ofReal M := by
    have := Norms.isProbabilityMeasure_squareMeasure (z := z) h3L
    have h1 := eLpNorm_le_of_ae_bound (p := 2) (f := ζ) (μ := squareMeasure z (3 * L)) (C := M)
      ((hc.aestronglyMeasurable (Spaces.isOpen_openSquare z (3 * L)).measurableSet).smul_measure _)
      (Norms.ae_squareMeasure (ae_restrict_of_forall_mem
        (Spaces.isOpen_openSquare z (3 * L)).measurableSet hb))
    simpa [avgNorm] using h1
  have hzero : posNorm (1 / 10) z (3 * L) (0 : Plane → Plane) = 0 := by
    simp [posNorm, avgNorm, fracSq, cellMean]
  obtain ⟨g, hg1, hg2, -, hg3⟩ := hT z L σ δ ρ (-k) e hL hδ0.le hδ hg.gauge.isCoeff.neg hg.sigma_mem
    hexc hres 1 0 0 (by norm_num) (by norm_num) le_rfl (by norm_num) 0 ζ p M 0 hM le_rfl hp
    (by
      intro φ hφ
      have := hs φ hφ
      simpa using this) hA (by rw [hzero]; simp)
  have hg1' : ContDiffOn ℝ 2 g (openSquare z (2 * L)) := hg1.of_le (by norm_cast)
  refine ⟨g, hg1', fun x hx => ?_, ?_⟩
  · have h1 := hg2 x hx
    have h2 : σ ≠ 0 := by linarith [hg.sigma_mem.1]
    simpa [h2] using h1
  · rw [add_zero] at hg3
    exact Norms.abs_le_of_avgNorm_top (by linarith) (by positivity)
      ((hc.mono hsub).sub hg1'.continuousOn) ((le_add_right le_self_add).trans hg3)

/-- The quotient in units of `s`: positive, continuous, with Harnack's inequality in the compact set
`K`, and almost harmonic in squares of side `2t` whose multiple of side `3t` lies in `K`. -/
theorem exists_unit_approx (hS : Good.HarnackGauged.Stmt) (hP : Good.GaugeProduct.Stmt)
    (hA : Good.GaugeAdjoint.Stmt) (hT : TK.Harmonic.Stmt) {N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (htN : 3 * t ≤ 4 * N) {D K : Set Plane} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDN : D ⊆ Metric.ball 0 N) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (s : ℝ), 0 < s →
      IsGaugedSquare η b ρ k e σ r δ a (4 * N * s) → δ ≤ δ₀ →
      ∀ w ∈ posSols η b ((fun x => a + s • x) '' D), ∀ f : Plane → ℝ,
        (∀ x, f x = w (a + s • x) / ρ (a + s • x)) →
        ContinuousOn f D ∧ (∀ x ∈ D, 0 < f x) ∧ (∀ x ∈ K, ∀ y ∈ K, f x ≤ C * f y) ∧
        ∀ M, 0 ≤ M → (∀ x ∈ K, f x ≤ M) → ∀ x, openSquare x (3 * t) ⊆ K →
          ∃ g : Plane → ℝ, ContDiffOn ℝ 2 g (openSquare x (2 * t)) ∧
            (∀ y ∈ openSquare x (2 * t), Δ g y = 0) ∧
            ∀ y ∈ openSquare x (2 * t), |f y - g y| ≤ C * δ * M := by
  have h4N : 0 < 4 * N := by linarith
  -- the sets in units of the side
  have hpre : ∀ E : Set Plane, (fun y : Plane => (4 * N) • y) ⁻¹' E =
      (fun y : Plane => (4 * N)⁻¹ • y) '' E := fun E => by
    ext y
    constructor
    · intro hy
      exact ⟨_, hy, inv_smul_smul₀ h4N.ne' y⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [smul_smul, mul_assoc, h4N.ne', hN.ne'] using hu
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := hS ((fun y : Plane => (4 * N) • y) ⁻¹' D)
    ((fun y : Plane => (4 * N) • y) ⁻¹' K) (hD.preimage (by fun_prop))
    (by rw [hpre]; exact hDc.image _ (by fun_prop)) (fun y hy i => by
      have h2 : ‖(4 * N) • y‖ < N := mem_ball_zero_iff.1 (hDN hy)
      rw [norm_smul, Real.norm_of_nonneg h4N.le] at h2
      have h3 : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
      simp only [PiLp.zero_apply, sub_zero]
      nlinarith) (by rw [hpre]; exact hK.image (by fun_prop)) (preimage_mono hKD)
  obtain ⟨C₂, hC₂, h2⟩ := exists_harmonic hT
  set τ := 3 * t / (4 * N) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (div_le_one h4N).2 htN
  refine ⟨min δ₁ τ, max C₁ (C₂ / τ), by positivity, by positivity,
    fun η b ρ k e σ r δ a s hs hg hδ w hw f hf => ?_⟩
  set D' := (fun x => a + s • x) '' D with hD'
  have hmem : ∀ x : Plane, x ∈ D → a + s • x ∈ D' := fun x hx => mem_image_of_mem _ hx
  have hDo : IsOpen D' := by
    have : D' = (fun x => s⁻¹ • (x - a)) ⁻¹' D := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [smul_smul, hs.ne'] using hu
      · intro hx
        exact ⟨_, hx, by simp [smul_smul, hs.ne']⟩
    rw [this]
    exact hD.preimage (by fun_prop)
  have hD'sub : D' ⊆ openSquare a (4 * N * s) := by
    rintro _ ⟨x, hx, rfl⟩ i
    have h3 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have h4 : ‖x‖ < N := mem_ball_zero_iff.1 (hDN hx)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_pos hs]
    nlinarith
  have hgl := hg.gauge.mono hDo hD'sub
  have hρ : ∀ x ∈ D', 0 < ρ x := fun x hx => hgl.pos hDo hx
  have hζc : ContinuousOn (fun x => w x / ρ x) D' :=
    hw.1.choose_spec.continuousOn.div (hgl.continuousOn hDo) fun x hx => (hρ x hx).ne'
  obtain ⟨q, hq, hqs⟩ :=
    posSols.exists_quotient hP hA hDo hg.measurable hg.norm_le hg.length_pos hρ hgl hw
  have hfe : f = fun x => (fun x => w x / ρ x) (a + s • x) := funext hf
  have hf0 : ∀ x ∈ D, 0 < f x := fun x hx => by
    rw [hf]; exact div_pos (hw.2 _ (hmem x hx)) (hρ _ (hmem x hx))
  refine ⟨?_, hf0, fun x hx y hy => ?_, fun M hM hfM x hx => ?_⟩
  · rw [hfe]
    exact hζc.comp (by fun_prop) hmem
  · have e1 : ∀ u : Plane, a + (4 * N * s) • ((4 * N)⁻¹ • u) = a + s • u := fun u => by
      rw [smul_smul]; congr 2; field_simp
    have e2 : (fun y => a + (4 * N * s) • y) '' ((fun y : Plane => (4 * N) • y) ⁻¹' D) = D' := by
      rw [hpre, image_image]
      simp only [e1, hD']
    have e3 : ∀ u ∈ K, (4 * N)⁻¹ • u ∈ (fun y : Plane => (4 * N) • y) ⁻¹' K := fun u hu => by
      rw [hpre]; exact mem_image_of_mem _ hu
    have h3 := h1 η b ρ k e σ r δ a (4 * N * s) hg (hδ.trans (min_le_left _ _)) w
      (by rwa [e2]) _ (e3 x hx) _ (e3 y hy)
    rw [e1, e1, ← hf, ← hf] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf0 y (hKD hy)).le)
  · -- the square of side `3 (t s)`
    have hside : 3 * (t * s) = τ * (4 * N * s) := by rw [hτ]; field_simp
    have hV : openSquare (a + s • x) (3 * (t * s)) ⊆ (fun x => a + s • x) '' K := by
      intro y hy
      refine ⟨s⁻¹ • (y - a), hx ?_, by simp [smul_smul, hs.ne']⟩
      rw [← mem_openSquare_affine (x := a) hs]
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel,
        show s * (3 * t) = 3 * (t * s) by ring]
      exact hy
    have hV' : openSquare (a + s • x) (3 * (t * s)) ⊆ D' := hV.trans (image_mono hKD)
    have hg' := Good.Smaller.proof η b ρ k e σ r δ a (a + s • x) (4 * N * s) τ hg ⟨hτ0, hτ1⟩
      (by rw [← hside]; exact hV'.trans hD'sub)
    rw [← hside] at hg'
    obtain ⟨g, hg1, hg2, hg3⟩ := h2 η b ρ k e σ r (δ / τ) (a + s • x) (t * s) M hg'
      ((div_le_one hτ0).2 (hδ.trans (min_le_right _ _))) hM _ q
      (fun z l hz => hq z l (hz.trans hV')) (hqs.mono hDo.measurableSet hV') (hζc.mono hV')
      (fun y hy => by
        obtain ⟨u, hu, rfl⟩ := hV hy
        have h3 := hf0 u (hKD hu)
        have h4 := hfM u hu
        rw [hf] at h3 h4
        rwa [abs_of_pos h3])
    have hmem2 : ∀ y ∈ openSquare x (2 * t),
        a + s • y ∈ openSquare (a + s • x) (2 * (t * s)) := fun y hy => by
      rw [show 2 * (t * s) = s * (2 * t) by ring]
      exact (mem_openSquare_affine hs).2 hy
    refine ⟨fun y => g (a + s • y), hg1.comp (by fun_prop) hmem2, fun y hy => ?_, fun y hy => ?_⟩
    · rw [laplacian_affine, hg2 _ (hmem2 y hy), mul_zero]
    · rw [hf]
      refine (hg3 _ (hmem2 y hy)).trans ?_
      have hδ0 := hg.delta_pos
      calc C₂ * (δ / τ * M) = C₂ / τ * δ * M := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

end PlanarDrift.RatiosB
