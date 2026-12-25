module

public import PlanarDrift.Proofs.Good.AssemblyRatios
public import PlanarDrift.Statements.Density.Suprema
import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine

/-! Rules for solutions of `𝓛* w = 0` (`x.s8.solution`, (8.8)): change of the field on null
sets, multiples, similarities `y ↦ z + l y`, and zero flux in disks. Proof of
`Density.SolutionRules.Stmt`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

/-! ### The class of the field, multiples -/

theorem posSols_congr {η : ℝ} {b b' : Plane → Plane} {V : Set Plane}
    (hb : b' =ᵐ[volume.restrict V] b) : posSols η b' V = posSols η b V := by
  have key : ∀ (c c' : Plane → Plane), c' =ᵐ[volume.restrict V] c →
      posSols η c' V ⊆ posSols η c V := by
    rintro c c' hc w ⟨⟨p, hp⟩, hpos⟩
    refine ⟨⟨p, hp.continuousOn, hp.h1Loc, fun φ hφ => ?_⟩, hpos⟩
    rw [← hp.eqn φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hc] with x hx
    rw [hx]
  exact Subset.antisymm (key _ _ hb) (key _ _ hb.symm)

theorem fluxSols_congr {η : ℝ} {b b' : Plane → Plane} {V : Set Plane}
    (hb : b' =ᵐ[volume.restrict V] b) : fluxSols η b' V = fluxSols η b V := by
  have key : ∀ (c c' : Plane → Plane), c' =ᵐ[volume.restrict V] c →
      fluxSols η c' V ⊆ fluxSols η c V := by
    rintro c c' hc w ⟨⟨p, hp, hf⟩, hpos⟩
    have e : ∀ φ : Plane → ℝ, ∫ x in V, ⟪p x + (η * w x) • c x, ∇ φ x⟫ =
        ∫ x in V, ⟪p x + (η * w x) • c' x, ∇ φ x⟫ := fun φ => by
      refine integral_congr_ae ?_
      filter_upwards [hc] with x hx
      rw [hx]
    exact ⟨⟨p, ⟨hp.continuousOn, hp.h1Loc, fun φ hφ => (e φ).trans (hp.eqn φ hφ)⟩,
      fun φ hφ => (e φ).trans (hf φ hφ)⟩, hpos⟩
  exact Subset.antisymm (key _ _ hb) (key _ _ hb.symm)

private theorem integral_const_mul_sol {η c : ℝ} {b p : Plane → Plane} {V : Set Plane}
    {w φ : Plane → ℝ} (h : ∫ x in V, ⟪p x + (η * w x) • b x, ∇ φ x⟫ = 0) :
    ∫ x in V, ⟪c • p x + (η * (c * w x)) • b x, ∇ φ x⟫ = 0 := by
  have e : ∀ x, ⟪c • p x + (η * (c * w x)) • b x, ∇ φ x⟫ =
      c * ⟪p x + (η * w x) • b x, ∇ φ x⟫ := fun x => by
    rw [← real_inner_smul_left]
    congr 1
    module
  simp_rw [e]
  rw [integral_const_mul, h, mul_zero]

theorem adjointSol_const_mul {η : ℝ} {b p : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : IsAdjointSol η b V w p) (c : ℝ) :
    IsAdjointSol η b V (fun x => c * w x) (fun x => c • p x) :=
  ⟨continuousOn_const.mul h.continuousOn, fun z l hz => (h.h1Loc z l hz).const_smul c,
    fun φ hφ => integral_const_mul_sol (h.eqn φ hφ)⟩

theorem posSols_const_mul {η : ℝ} {b : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : w ∈ posSols η b V) {c : ℝ} (hc : 0 < c) : (fun x => c * w x) ∈ posSols η b V := by
  obtain ⟨⟨p, hp⟩, hpos⟩ := h
  exact ⟨⟨_, adjointSol_const_mul hp c⟩, fun x hx => mul_pos hc (hpos x hx)⟩

theorem fluxSols_const_mul {η : ℝ} {b : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : w ∈ fluxSols η b V) {c : ℝ} (hc : 0 < c) : (fun x => c * w x) ∈ fluxSols η b V := by
  obtain ⟨⟨p, hp, hf⟩, hpos⟩ := h
  exact ⟨⟨_, adjointSol_const_mul hp c, fun φ hφ => integral_const_mul_sol (hf φ hφ)⟩,
    fun x hx => mul_pos hc (hpos x hx)⟩

/-! ### Similarities -/

theorem gradient_comp_affine {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (z : Plane) (l : ℝ)
    (y : Plane) : ∇ (fun y => φ (z + l • y)) y = l • ∇ φ (z + l • y) := by
  have h1 : HasFDerivAt (fun y : Plane => z + l • y) (l • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul l).const_add z
  have h2 := (hφ (z + l • y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => φ (z + l • y)) y = l • fderiv ℝ φ (z + l • y) := by
    refine h2.fderiv.trans ?_
    ext v
    simp
  rw [gradient, h3, map_smul]
  rfl

theorem closure_square_affine {z x : Plane} {l t : ℝ} (hl : 0 < l) {V : Set Plane}
    (h : closure (openSquare x t) ⊆ (fun y => z + l • y) ⁻¹' V) :
    closure (openSquare (z + l • x) (l * t)) ⊆ V := by
  let e : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero l hl.ne').trans (Homeomorph.addLeft z)
  have he : ∀ y, e y = z + l • y := fun _ => rfl
  have h1 : openSquare (z + l • x) (l * t) = e '' openSquare x t := by
    rw [e.image_eq_preimage_symm]
    ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [mem_preimage, e.symm_apply_apply, he]
    refine forall_congr' fun i => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show z i + l * y i - (z i + l * x i) = l * (y i - x i) by ring, abs_mul, abs_of_pos hl,
      mul_div_assoc, mul_lt_mul_iff_right₀ hl]
  rw [h1, ← e.image_closure]
  rintro _ ⟨y, hy, rfl⟩
  exact h hy

theorem fluxTest_comp_inv_affine {z : Plane} {l : ℝ} {V : Set Plane} {φ : Plane → ℝ}
    (hφ : IsFluxTest ((fun y : Plane => z + l • y) ⁻¹' V) φ) (hl : l ≠ 0) :
    IsFluxTest V (fun x => φ (l⁻¹ • (-z + x))) := by
  let e : Plane ≃ₜ Plane :=
    (Homeomorph.addLeft (-z)).trans (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl))
  refine ⟨hφ.contDiff.comp (by fun_prop), hφ.compact.comp_homeomorph e, fun x hx => ?_⟩
  have hg : ∇ (fun x => φ (l⁻¹ • (-z + x))) = fun x => l⁻¹ • ∇ φ (e x) := by
    funext x
    have h := gradient_comp_affine (hφ.contDiff.differentiable (by simp)) (-(l⁻¹ • z)) l⁻¹ x
    have h1 : ∀ x, -(l⁻¹ • z) + l⁻¹ • x = l⁻¹ • (-z + x) := fun x => by module
    simp only [h1] at h
    exact h
  rw [hg] at hx
  have hx2 : x ∈ tsupport (fun x => ∇ φ (e x)) :=
    closure_mono (Function.support_const_smul_subset l⁻¹ fun x => ∇ φ (e x)) hx
  have h1 := hφ.support (tsupport_comp_subset_preimage (∇ φ) e.continuous hx2)
  have h2 : z + l • l⁻¹ • (-z + x) ∈ V := h1
  rwa [smul_inv_smul₀ hl, add_neg_cancel_left] at h2

private theorem integral_affine {η : ℝ} {b p : Plane → Plane} {V : Set Plane} {w φ : Plane → ℝ}
    (z : Plane) {l : ℝ} (hl : l ≠ 0) (hφ : Differentiable ℝ φ)
    (h : ∫ x in V, ⟪p x + (η * w x) • b x, ∇ (fun x => φ (l⁻¹ • (-z + x))) x⟫ = 0) :
    ∫ y in (fun y : Plane => z + l • y) ⁻¹' V,
      ⟪l • p (z + l • y) + (l * η * w (z + l • y)) • b (z + l • y), ∇ φ y⟫ = 0 := by
  set ψ : Plane → ℝ := fun x => φ (l⁻¹ • (-z + x)) with hψ
  have hd : Differentiable ℝ ψ := hφ.comp (by fun_prop)
  have e : ∀ y, ⟪l • p (z + l • y) + (l * η * w (z + l • y)) • b (z + l • y), ∇ φ y⟫ =
      l ^ 2 * ⟪p (z + l • y) + (η * w (z + l • y)) • b (z + l • y), ∇ ψ (z + l • y)⟫ := fun y => by
    have h1 : φ = fun y => ψ (z + l • y) := by
      funext y
      simp only [hψ, neg_add_cancel_left, inv_smul_smul₀ hl]
    conv_lhs => rw [h1]
    have h2 : l • p (z + l • y) + (l * η * w (z + l • y)) • b (z + l • y) =
        l • (p (z + l • y) + (η * w (z + l • y)) • b (z + l • y)) := by module
    rw [gradient_comp_affine hd, h2, real_inner_smul_right, real_inner_smul_left]
    ring
  simp_rw [e]
  rw [integral_const_mul,
    Spaces.setIntegral_affine z hl V fun x => ⟪p x + (η * w x) • b x, ∇ ψ x⟫, h]
  simp

theorem adjointSol_affine {η : ℝ} {b p : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : IsAdjointSol η b V w p) (z : Plane) {l : ℝ} (hl : 0 < l) :
    IsAdjointSol (l * η) (fun y => b (z + l • y)) ((fun y => z + l • y) ⁻¹' V)
      (fun y => w (z + l • y)) (fun y => l • p (z + l • y)) := by
  refine ⟨h.continuousOn.comp (by fun_prop) fun _ hy => hy, fun x t hx => ?_, fun φ hφ => ?_⟩
  · have h1 := (h.h1Loc _ _ (closure_square_affine hl hx)).comp_affine z hl.ne'
    rwa [GaugeNorms.preimage_square z x t hl] at h1
  · exact integral_affine z hl.ne' (hφ.contDiff.differentiable (by simp))
      (h.eqn _ (Spaces.isTest_comp_inv_affine hφ hl.ne'))

theorem posSols_affine {η : ℝ} {b : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : w ∈ posSols η b V) (z : Plane) {l : ℝ} (hl : 0 < l) :
    (fun y => w (z + l • y)) ∈
      posSols (l * η) (fun y => b (z + l • y)) ((fun y => z + l • y) ⁻¹' V) := by
  obtain ⟨⟨p, hp⟩, hpos⟩ := h
  exact ⟨⟨_, adjointSol_affine hp z hl⟩, fun x hx => hpos _ hx⟩

theorem fluxSols_affine {η : ℝ} {b : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : w ∈ fluxSols η b V) (z : Plane) {l : ℝ} (hl : 0 < l) :
    (fun y => w (z + l • y)) ∈
      fluxSols (l * η) (fun y => b (z + l • y)) ((fun y => z + l • y) ⁻¹' V) := by
  obtain ⟨⟨p, hp, hf⟩, hpos⟩ := h
  exact ⟨⟨_, adjointSol_affine hp z hl, fun φ hφ => integral_affine z hl.ne'
    (hφ.contDiff.differentiable (by simp)) (hf _ (fluxTest_comp_inv_affine hφ hl.ne'))⟩,
    fun x hx => hpos _ hx⟩

theorem mem_sols_shift {η : ℝ} {b : Plane → Plane} {V : Set Plane} {w : Plane → ℝ} (z : Plane) :
    ((fun x => w (x + z)) ∈ posSols η (fun x => b (x + z)) {x | x + z ∈ V} ↔ w ∈ posSols η b V) ∧
    ((fun x => w (x + z)) ∈ fluxSols η (fun x => b (x + z)) {x | x + z ∈ V} ↔
      w ∈ fluxSols η b V) := by
  have e : ∀ x : Plane, z + (1 : ℝ) • x = x + z := fun x => by rw [one_smul, add_comm]
  have e' : ∀ x : Plane, -z + (1 : ℝ) • x + z = x := fun x => by simp
  have hV : (fun y : Plane => -z + (1 : ℝ) • y) ⁻¹' {x | x + z ∈ V} = V := by
    ext x
    simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := posSols_affine h (-z) one_pos
    simpa only [e', one_mul, hV] using this
  · have := posSols_affine h z one_pos
    simp only [e, one_mul] at this
    exact this
  · have := fluxSols_affine h (-z) one_pos
    simpa only [e', one_mul, hV] using this
  · have := fluxSols_affine h z one_pos
    simp only [e, one_mul] at this
    exact this

theorem mem_posSols_scale {η S : ℝ} (hS : 0 < S) {b : Plane → Plane} {V : Set Plane}
    {w : Plane → ℝ} : (fun x => w (S • x)) ∈
      posSols (S * η) (fun x => b (S • x)) {x | S • x ∈ V} ↔ w ∈ posSols η b V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := posSols_affine h 0 (inv_pos.2 hS)
    have hV : (fun y : Plane => S⁻¹ • y) ⁻¹' {x | S • x ∈ V} = V := by
      ext x
      simp [smul_inv_smul₀ hS.ne']
    simpa only [zero_add, smul_inv_smul₀ hS.ne', inv_mul_cancel_left₀ hS.ne', hV] using this
  · have := posSols_affine h 0 hS
    simp only [zero_add] at this
    exact this

/-! ### Zero flux in a disk -/

theorem isTest_of_fluxTest_ball {φ : Plane → ℝ} {y : Plane} {r : ℝ} (hr : 0 < r)
    (hφ : IsFluxTest (ball y r) φ) : IsTest (ball y r) φ := by
  have hK : IsCompact (tsupport (∇ φ)) :=
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _)
      (hφ.support.trans ball_subset_closedBall)
  obtain ⟨t, ht, hsub⟩ : ∃ t ∈ Ioo 0 r, tsupport (∇ φ) ⊆ closedBall y t := by
    rcases (tsupport (∇ φ)).eq_empty_or_nonempty with h | h
    · exact ⟨r / 2, ⟨by linarith, by linarith⟩, h ▸ empty_subset _⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn h
        (f := fun z => dist z y) (by fun_prop)
      have h1 : dist x y < r := hφ.support hx
      refine ⟨max (r / 2) (dist x y), ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) h1⟩,
        fun z hz => mem_closedBall.2 ((show dist z y ≤ dist x y from hmax hz).trans
          (le_max_right _ _))⟩
  obtain ⟨M, hM⟩ : ∃ M, tsupport φ ⊆ closedBall y M :=
    hφ.compact.isBounded.subset_closedBall y
  refine ⟨hφ.contDiff, hφ.compact, Subset.trans (closure_minimal (fun x hx => ?_)
    isClosed_closedBall) (closedBall_subset_ball ht.2)⟩
  by_contra hxt
  rw [mem_closedBall, not_le, dist_eq_norm] at hxt
  refine hx ?_
  have hpos : 0 < ‖x - y‖ := ht.1.trans hxt
  set T : ℝ := max 1 ((M + 1) / ‖x - y‖) with hT
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (y + s • (x - y)))
      (fderiv ℝ φ (y + s • (x - y)) (x - y)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    exact ((hφ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
  have hz : ∀ s : ℝ, 1 ≤ s → fderiv ℝ φ (y + s • (x - y)) = 0 := fun s hs => by
    have h1 : y + s • (x - y) ∉ tsupport (∇ φ) := fun h => by
      have h2 := hsub h
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at h2
      nlinarith
    have h2 := image_eq_zero_of_notMem_tsupport h1
    rw [gradient, LinearIsometryEquiv.map_eq_zero_iff] at h2
    exact h2
  have h1 : φ (y + T • (x - y)) = φ (y + (1 : ℝ) • (x - y)) := by
    refine constant_of_has_deriv_right_zero (f := fun s : ℝ => φ (y + s • (x - y))) (a := 1)
      (b := T) (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s hs => ?_) T
      ⟨le_max_left _ _, le_rfl⟩
    have := (hd s).hasDerivWithinAt (s := Ici s)
    rwa [hz s hs.1] at this
  have h2 : φ (y + T • (x - y)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h3 := hM h
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))] at h3
    have h4 : (M + 1) / ‖x - y‖ * ‖x - y‖ ≤ T * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at h4
    linarith
  rw [one_smul, add_sub_cancel] at h1
  rw [← h1, h2]

theorem fluxSols_ball (η : ℝ) (b : Plane → Plane) (y : Plane) (r : ℝ) :
    fluxSols η b (ball y r) = posSols η b (ball y r) := by
  refine Subset.antisymm (fun w hw => ⟨hw.1.imp fun p hp => hp.1, hw.2⟩) ?_
  rintro w ⟨⟨p, hp⟩, hpos⟩
  refine ⟨⟨p, hp, fun φ hφ => ?_⟩, hpos⟩
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    simp
  · exact hp.eqn φ (isTest_of_fluxTest_ball hr hφ)

end DensitySup

open DensitySup in
/-- `x.s8.solution`, (8.8): the rules for `𝒫(V)` and for zero flux. -/
theorem Density.SolutionRules.proof : Density.SolutionRules.Stmt := by
  intro η b _ _ V hV
  refine ⟨fun b' hb' => ⟨posSols_congr (ae_restrict_of_ae hb'),
    fluxSols_congr (ae_restrict_of_ae hb')⟩, fun W hW _ w hw => posSols.mono hV hW hw,
    fun w hw c hc => posSols_const_mul hw hc, fun z w => (mem_sols_shift z).1,
    fun S w hS => mem_posSols_scale hS, fluxSols_ball η b, fun y r hVB w hw => ?_⟩
  rw [← fluxSols_ball] at hw
  exact fluxSols.mono isOpen_ball hVB hw

end PlanarDrift
