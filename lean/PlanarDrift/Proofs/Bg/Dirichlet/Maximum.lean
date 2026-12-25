-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich

/-! The targets `Bg.WeakMaximum` and `Bg.BoundaryMaximum` (`b.maxprinciple.weak`, §6.4): the
maximum principle for weak subsolutions and for solutions with continuous boundary values. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open DirichletAux Spaces

/-- `b.maxprinciple.weak`, first form: a subsolution with `(u-M)₊ ∈ H¹₀(U)` is at most `M`. -/
theorem Bg.WeakMaximum.proof : Bg.WeakMaximum.Stmt := by
  intro U ρ k hU hb hc u p hu hsub M hM
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨r, hr⟩ := hM
  have hsubM : IsH1 U (fun x => u x - M) p := by
    have h := hu.sub (IsH1.const M)
    rwa [sub_zero] at h
  have hpos := hsubM.posPart hU
  have e : r =ᵐ[volume.restrict U] {x | 0 < u x - M}.indicator p :=
    hr.toIsH1.grad_unique hU hpos
  have h0 := hsub _ _ hr (Eventually.of_forall fun x => le_max_right _ _)
  have h1 : ∫ x in U, ⟪flux ρ k p x, r x⟫ = ∫ x in U, ρ x * ‖r x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [e] with x hx
    by_cases h : x ∈ {x | 0 < u x - M}
    · rw [indicator_of_mem h] at hx
      rw [hx, inner_flux_self]
    · rw [indicator_of_notMem h] at hx
      simp [hx]
  obtain ⟨K, hK, hbd⟩ := hc.bounds
  have i1 : Integrable (fun x => ‖r x‖ ^ 2) (volume.restrict U) :=
    hr.gradMemLp.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ρ x * ‖r x‖ ^ 2) (volume.restrict U) :=
    i1.bdd_mul (c := K) hc.aestronglyMeasurable_rho (hbd.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_le]
      have : 0 < K⁻¹ := inv_pos.2 hK
      exact ⟨by linarith [hx.1], hx.2.1⟩)
  have h2 : ∫ x in U, ‖r x‖ ^ 2 = 0 := by
    have h3 : K⁻¹ * ∫ x in U, ‖r x‖ ^ 2 ≤ ∫ x in U, ρ x * ‖r x‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono_ae (i1.const_mul _) i2
        (hbd.mono fun x hx => mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _))
    have h4 : K⁻¹ * ∫ x in U, ‖r x‖ ^ 2 ≤ 0 := h3.trans (h1 ▸ h0)
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (inv_pos.2 hK))
      (integral_nonneg fun x => sq_nonneg _)
  obtain ⟨C, hC, hPo⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hUl⟩ := exists_subset_openSquare hb
  have hp := IsH10.poincare_of_subset (C := C) hU hUl
    (fun v q h => (hPo 0 l hl v q).1 _ (isOpen_openSquare 0 l) Subset.rfl h) hr
  rw [h2, mul_zero] at hp
  have i3 : Integrable (fun x => max (u x - M) 0 ^ 2) (volume.restrict U) :=
    hr.memLp.integrable_sq
  have h5 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i3).1
    (le_antisymm hp (integral_nonneg fun x => sq_nonneg _))
  filter_upwards [h5] with x hx
  have h6 : max (u x - M) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
  have := le_max_left (u x - M) 0
  linarith

/-- `b.maxprinciple.weak`, second form: a solution with continuous boundary values `g` is at most
the maximum of `g` on the boundary. -/
theorem Bg.BoundaryMaximum.proof : Bg.BoundaryMaximum.Stmt := by
  intro U ρ k hU hb hc v g p pg hv hg sol hd hcont m hm
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hsol : ∀ w r, IsH10 U w r → ∫ x in U, ⟪flux ρ k p x, r x⟫ = 0 := by
    intro w r hw
    have h := Bg.WeakSolH10.proof U ρ k 0 p 0 hU hc MemLp.zero MemLp.zero hv.gradMemLp sol w r hw
    simpa using h
  have step : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂volume.restrict U, v x ≤ m + ε := by
    intro ε hε
    refine Bg.WeakMaximum.proof U ρ k hU hb hc v p hv (fun w r hw _ => (hsol w r hw).le)
      (m + ε) ?_
    -- the positive part of `v - m - ε`
    have ha : IsH1 U (fun x => v x - (m + ε)) p := by
      have h := hv.sub (IsH1.const (m + ε))
      rwa [sub_zero] at h
    have ha' := ha.posPart hU
    have hgm : IsH1 U (fun x => g x - (m + ε)) pg := by
      have h := hg.sub (IsH1.const (m + ε))
      rwa [sub_zero] at h
    have hgm' := hgm.posPart hU
    -- the boundary part vanishes near the boundary
    set K : Set Plane := closure U ∩ g ⁻¹' Ici (m + ε) with hKdef
    have hKc : IsCompact K :=
      hb.isCompact_closure.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
    have hKU : K ⊆ U := by
      intro x hx
      by_contra h
      have h1 : x ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hx.1, h⟩
      have h2 : m + ε ≤ g x := hx.2
      linarith [hm x h1]
    have e : (fun x => max (g x - (m + ε)) 0) =ᵐ[volume.restrict U]
        K.indicator (fun x => max (g x - (m + ε)) 0) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      by_cases h : x ∈ K
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        refine max_eq_right (le_of_lt (sub_neg.2 ?_))
        exact not_le.1 fun h' => h ⟨subset_closure hx, h'⟩
    have hb1 := Bg.H10OfCompact.proof U K hU hKc hKU _ _ (hgm'.congr_ae e .rfl) fun x hx =>
      indicator_of_notMem hx _
    -- the difference `v - g`
    have hd' : IsH10 U (fun x => v x - g x) (fun x => p x - pg x) := hd
    have hplus := hd'.posPart hU
    have hminus := hd'.neg.posPart hU
    have hsum := (hplus.add hminus).add hb1
    refine ⟨_, Bg.H10Sandwich.proof U hU _ _ _ _ ha' hsum ?_⟩
    filter_upwards [e] with x hx
    refine ⟨le_max_right _ _, ?_⟩
    simp only [Pi.add_apply, Pi.neg_apply, ← hx]
    refine max_le ?_ (by positivity)
    have h1 := le_max_left (v x - g x) 0
    have h2 := le_max_left (g x - (m + ε)) 0
    have h3 := le_max_right (-(v x - g x)) 0
    linarith
  have h := ae_all_iff.2 fun n : ℕ => step (1 / (n + 1)) Nat.one_div_pos_of_nat
  filter_upwards [h] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).trans (by linarith)

end PlanarDrift
