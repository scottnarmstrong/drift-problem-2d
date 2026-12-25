module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Bg.SpacesNew.Dominated

/-! Target `Bg.H1Chain`, node `b.h1` (used without a proof, §8.3): the chain rule in `H¹`. A
function of class `C¹` of a test function by calculus, of a function in `H¹₀` by density, and of a
function in `H¹` by a cut-off near the support of the test function. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open Spaces

namespace Spaces

/-- A function with a bounded derivative is Lipschitz. -/
theorem abs_sub_le_of_hasDerivAt {F F' : ℝ → ℝ} {M : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t ∧ |F' t| ≤ M) (s t : ℝ) : |F s - F t| ≤ M * |s - t| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hF x).1.hasDerivWithinAt) (fun x _ => (hF x).2) (mem_univ t) (mem_univ s)

/-- If `v n → u` almost everywhere, then `(G (v n) - G u) p → 0` in `L²`, for `G` continuous and
bounded and `p` in `L²`. -/
theorem tendsto_eLpNorm_comp_sub_smul {μ : Measure Plane} {G : ℝ → ℝ} {M : ℝ}
    (hG : Continuous G) (hM : ∀ t, |G t| ≤ M) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : AEStronglyMeasurable u μ) (hp : MemLp p 2 μ) {v : ℕ → Plane → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => eLpNorm (fun x => (G (v n x) - G (u x)) • p x) 2 μ) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => (G (v n x) - G (u x)) • p x) μ := fun n =>
    ((hG.comp_aestronglyMeasurable (hv n)).sub
      (hG.comp_aestronglyMeasurable hu)).smul hp.aestronglyMeasurable
  have hq : MemLp (fun x => (2 * M) * ‖p x‖) 2 μ := hp.norm.const_mul _
  have hb : ∀ n x, ‖(G (v n x) - G (u x)) • p x‖ ≤ ‖(2 * M) * ‖p x‖‖ := fun n x => by
    have h1 : |G (v n x) - G (u x)| ≤ 2 * M := by
      have h2 := abs_sub (G (v n x)) (G (u x))
      linarith [hM (v n x), hM (u x)]
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) (norm_nonneg _)
  refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le hm hq hb ?_
  · filter_upwards [hae] with x hx
    have h3 := (((hG.tendsto (u x)).comp hx).sub_const (G (u x))).smul_const (p x)
    rw [sub_self, zero_smul] at h3
    exact h3

end Spaces

/-- The chain rule for a test function. -/
theorem IsTest.isH1_comp {U : Set Plane} (hU : IsOpen U) {ψ : Plane → ℝ} (hψ : IsTest U ψ)
    {F F' : ℝ → ℝ} {M : ℝ} (hF : ∀ t, HasDerivAt F (F' t) t ∧ |F' t| ≤ M) (hF' : Continuous F')
    (h0 : F 0 = 0) : IsH1 U (fun x => F (ψ x)) (fun x => F' (ψ x) • ∇ ψ x) := by
  have hFd : Differentiable ℝ F := fun t => (hF t).1.differentiableAt
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨hFd, by rwa [show deriv F = F' from funext fun t => (hF t).1.deriv]⟩
  have hg : ∇ (fun x => F (ψ x)) = fun x => F' (ψ x) • ∇ ψ x := by
    funext x
    have h1 : HasFDerivAt (fun x => F (ψ x)) (F' (ψ x) • fderiv ℝ ψ x) x :=
      (hF _).1.comp_hasFDerivAt x (hψ.differentiable x).hasFDerivAt
    rw [gradient, gradient, h1.fderiv, map_smul]
  have hm : MemLp (fun x => F (ψ x)) 2 (volume.restrict U) :=
    (hψ.memLp 2 _).of_le_mul (c := M) (hFc.continuous.comp hψ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa [h0] using abs_sub_le_of_hasDerivAt hF (ψ x) 0)
  have hgm : MemLp (fun x => F' (ψ x) • ∇ ψ x) 2 (volume.restrict U) :=
    (hψ.memLp_gradient 2 _).of_le_mul (c := M)
      ((hF'.comp hψ.continuous).smul hψ.continuous_gradient).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hF _).2 (norm_nonneg _))
  rw [← hg] at hgm ⊢
  exact Bg.H1OfContDiff.proof U hU _
    (hFc.comp (hψ.contDiff.of_le (by exact_mod_cast le_top))).contDiffOn hm hgm

/-- The chain rule for a function in `H¹₀`. -/
theorem IsH10.isH1_comp {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 U u p) {F F' : ℝ → ℝ} {M : ℝ} (hF : ∀ t, HasDerivAt F (F' t) t ∧ |F' t| ≤ M)
    (hF' : Continuous F') (h0 : F 0 = 0) :
    IsH1 U (fun x => F (u x)) (fun x => F' (u x) • p x) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).1.continuousAt
  have hm : MemLp (fun x => F (u x)) 2 (volume.restrict U) :=
    h.memLp.of_le_mul (c := M) (hFc.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simpa [h0] using abs_sub_le_of_hasDerivAt hF (u x) 0)
  have hgm : MemLp (fun x => F' (u x) • p x) 2 (volume.restrict U) :=
    h.gradMemLp.of_le_mul (c := M)
      ((hF'.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable).smul
        h.gradMemLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hF _).2 (norm_nonneg _))
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  have hmeas : TendstoInMeasure (volume.restrict U) φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hψ : ∀ n, IsH1 U (fun x => F (φ (ns n) x)) (fun x => F' (φ (ns n) x) • ∇ (φ (ns n)) x) :=
    fun n => (hφ (ns n)).isH1_comp hU hF hF' h0
  have hF'm : ∀ n, AEStronglyMeasurable (fun x => F' (φ (ns n) x)) (volume.restrict U) :=
    fun n => (hF'.comp (hφ (ns n)).continuous).aestronglyMeasurable
  refine IsH1.of_tendsto hψ hm hgm ?_ ?_
  · exact tendsto_eLpNorm_of_norm_le M (fun n => ((hψ n).memLp.sub hm).aestronglyMeasurable)
      (fun n x => abs_sub_le_of_hasDerivAt hF _ _) (h1.comp hns.tendsto_atTop)
  · have ta : Tendsto (fun n => eLpNorm (fun x => F' (φ (ns n) x) • (∇ (φ (ns n)) x - p x)) 2
        (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_norm_le M (fun n => (hF'm n).smul
        (((hφ (ns n)).memLp_gradient 2 _).sub h.gradMemLp).aestronglyMeasurable) (fun n x => ?_)
        (h2.comp hns.tendsto_atTop)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hF _).2 (norm_nonneg _)
    have tb := tendsto_eLpNorm_comp_sub_smul hF' (fun t => (hF t).2) h.memLp.aestronglyMeasurable
      h.gradMemLp (fun n => (hφ (ns n)).continuous.aestronglyMeasurable) hae
    refine (tendsto_eLpNorm_add one_le_two ta tb).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply, smul_sub, sub_smul]
    abel

/-- The chain rule for a function in `H¹` and a function of class `C¹` with a bounded derivative. -/
theorem IsH1.comp_of_bounded_deriv {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U u p) {F F' : ℝ → ℝ} {M : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t ∧ |F' t| ≤ M) (hF' : Continuous F')
    (hm : MemLp (fun x => F (u x)) 2 (volume.restrict U)) :
    IsH1 U (fun x => F (u x)) (fun x => F' (u x) • p x) := by
  refine ⟨hm, h.gradMemLp.of_le_mul (c := M)
    ((hF'.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable).smul
      h.gradMemLp.aestronglyMeasurable) (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hF _).2 (norm_nonneg _)), fun φ hφ i => ?_⟩
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTest_one_nhds hφ.compact hU hφ.support
  have key := ((h.mul_cutoff hU hθ).isH1_comp hU (F := fun t => F t - F 0) (M := M)
    (fun t => ⟨(hF t).1.sub_const _, (hF t).2⟩) hF' (sub_self _)).weakGrad φ hφ i
  have hd : ∀ x ∉ tsupport φ, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]; rfl
  have hint : ∫ x in U, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hd x fun h => hx
      (hφ.support h), hφ.integral_fderiv_apply]
  have hdm : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict U) :=
    hφ.memLp_fderiv_apply _ 2 _
  have e1 : ∫ x in U, (F (θ x * u x) - F 0) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ∫ x in U, F (u x) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have h3 : ∀ x, (F (θ x * u x) - F 0) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        F (u x) * fderiv ℝ φ x (EuclideanSpace.single i 1) -
          F 0 * fderiv ℝ φ x (EuclideanSpace.single i 1) := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [show θ x = 1 from (hθ1 x hx).self_of_nhds, one_mul, sub_mul]
      · rw [hd x hx]; ring
    have i1 : Integrable (fun x => F (u x) * fderiv ℝ φ x (EuclideanSpace.single i 1))
        (volume.restrict U) := hm.integrable_mul hdm
    have i2 : Integrable (fun x => F 0 * fderiv ℝ φ x (EuclideanSpace.single i 1))
        (volume.restrict U) := ((hφ.continuous_fderiv_apply _).integrable_of_hasCompactSupport
          (hφ.hasCompactSupport_fderiv_apply _)).restrict.const_mul _
    simp only [h3]
    rw [integral_sub i1 i2, integral_const_mul, hint, mul_zero, sub_zero]
  rw [← e1, key]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · have h1 : θ x = 1 := (hθ1 x hx).self_of_nhds
    have h0 : ∇ θ x = 0 := by
      rw [gradient, (hθ1 x hx).fderiv_eq, fderiv_const_apply, map_zero]
    simp only [h1, h0, one_mul, one_smul, smul_zero, add_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- A function of class `C¹` on `[c, ∞)` extended by its tangent. -/
theorem Spaces.hasDerivAt_tangent_extension {F F' : ℝ → ℝ} {c : ℝ}
    (hF : ∀ t ∈ Ici c, HasDerivAt F (F' t) t) (t : ℝ) :
    HasDerivAt (fun t => F (max t c) + F' c * (min t c - c)) (F' (max t c)) t := by
  have hl : ∀ s, s ≤ c → F (max s c) + F' c * (min s c - c) = F c + F' c * (s - c) :=
    fun s hs => by rw [max_eq_right hs, min_eq_left hs]
  have hr : ∀ s, c ≤ s → F (max s c) + F' c * (min s c - c) = F s :=
    fun s hs => by rw [max_eq_left hs, min_eq_right hs, sub_self, mul_zero, add_zero]
  have hL : ∀ s, HasDerivAt (fun s => F c + F' c * (s - c)) (F' c) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const c).const_mul (F' c)).const_add (F c)
  rcases lt_trichotomy t c with h | h | h
  · rw [max_eq_right h.le]
    exact (hL t).congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun s hs => hl s hs.le)
  · subst h
    rw [max_self]
    have h1 := ((hL t).hasDerivWithinAt (s := Iic t)).congr (fun s hs => hl s hs) (hl t le_rfl)
    have h2 := ((hF t self_mem_Ici).hasDerivWithinAt (s := Ici t)).congr
      (fun s hs => hr s hs) (hr t le_rfl)
    have h3 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · rw [max_eq_left h.le]
    exact (hF t h.le).congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun s hs => hr s hs.le)

theorem Bg.H1Chain.proof : Bg.H1Chain.Stmt := by
  intro U hU u p h F F' M hm
  refine ⟨fun hF hF' => h.comp_of_bounded_deriv hU hF hF' hm, fun c hF hF' hc => ?_⟩
  have e1 : (fun x => F (max (u x) c) + F' c * (min (u x) c - c)) =ᵐ[volume.restrict U]
      fun x => F (u x) := hc.mono fun x hx => by
    simp only [max_eq_left hx, min_eq_right hx, sub_self, mul_zero, add_zero]
  have e2 : (fun x => F' (max (u x) c) • p x) =ᵐ[volume.restrict U] fun x => F' (u x) • p x :=
    hc.mono fun x hx => by simp only [max_eq_left hx]
  exact (h.comp_of_bounded_deriv hU (F := fun t => F (max t c) + F' c * (min t c - c))
    (F' := fun t => F' (max t c)) (M := M)
    (fun t => ⟨hasDerivAt_tangent_extension (fun s hs => (hF s hs).1) t,
      (hF _ (le_max_right _ _)).2⟩)
    (hF'.comp_continuous (by fun_prop) fun t => le_max_right _ _) (hm.ae_eq e1.symm)).congr_ae
    e1 e2

end PlanarDrift
