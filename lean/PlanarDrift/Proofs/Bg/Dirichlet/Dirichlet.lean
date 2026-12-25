module

public import PlanarDrift.Proofs.Bg.Dirichlet.LaxMilgram

/-! The target `Bg.Dirichlet` (`b.dirichlet`, §6.1, §6.4): the Dirichlet problem for
`-∇·(𝐚∇u) + αu = q + ∇·g` with the boundary values of `V ∈ H¹(U)`. It is `Bg.LaxMilgram` for
`u - V`. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open DirichletAux

/-- `b.dirichlet`: existence and uniqueness for the Dirichlet problem with boundary values. -/
theorem Bg.Dirichlet.proof : Bg.Dirichlet.Stmt := by
  intro U ρ k α hU hb hc hα V pV hV g q hg hq
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hFV : MemLp (flux ρ k pV) 2 (volume.restrict U) := hc.memLp_flux hV.gradMemLp
  set G : Plane → Plane := fun x => g x + flux ρ k pV x with hGdef
  set f : Plane → ℝ := fun x => q x - α * V x with hfdef
  have hG : MemLp G 2 (volume.restrict U) := hg.add hFV
  have hf : MemLp f 2 (volume.restrict U) := hq.sub (hV.memLp.const_mul α)
  have hco : ∀ φ, IsTest U φ → ∀ M : ℝ, 0 < M →
      (∀ᵐ x ∂volume.restrict U, M⁻¹ ≤ ρ x ∧ ρ x ≤ M ∧ |k x| ≤ M) →
      M⁻¹ * ∫ x in U, ‖∇ φ x‖ ^ 2 ≤ ∫ x in U, (ρ x * ‖∇ φ x‖ ^ 2 +
        φ x * ⟪(0 : Plane → Plane) x + (0 : Plane → Plane) x, ∇ φ x⟫ + α * φ x ^ 2) := by
    intro φ hφ M _ hbd
    have h1 : Integrable (fun x => ‖∇ φ x‖ ^ 2) (volume.restrict U) :=
      (hφ.memLp_gradient 2 _).integrable_norm_pow two_ne_zero
    have h2 : Integrable (fun x => ρ x * ‖∇ φ x‖ ^ 2) (volume.restrict U) :=
      h1.bdd_mul (c := M) hc.aestronglyMeasurable_rho (hbd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_le]
        have : 0 < M⁻¹ := inv_pos.2 ‹_›
        exact ⟨by linarith [hx.1], hx.2.1⟩)
    have h3 : Integrable (fun x => α * φ x ^ 2) (volume.restrict U) :=
      (hφ.memLp 2 _).integrable_sq.const_mul α
    have h23 : Integrable (fun x => ρ x * ‖∇ φ x‖ ^ 2 + α * φ x ^ 2) (volume.restrict U) :=
      h2.add h3
    rw [← integral_const_mul]
    refine integral_mono_ae (h1.const_mul _) ?_ (hbd.mono fun x hx => ?_)
    · simpa using h23
    · have := mul_le_mul_of_nonneg_right hx.1 (sq_nonneg ‖∇ φ x‖)
      have := mul_nonneg hα (sq_nonneg (φ x))
      simp only [Pi.zero_apply, add_zero, inner_zero_left, mul_zero]
      linarith
  obtain ⟨M, hM, hbd⟩ := hc.bounds
  obtain ⟨v, pv, hv, heq, huniq⟩ := Bg.LaxMilgram.proof U ρ k (fun _ => α) 0 0 M⁻¹ hU hb hc
    (memLp_top_const α) MemLp.zero MemLp.zero (inv_pos.2 hM)
    (fun φ hφ => hco φ hφ M hM hbd) f G hf hG
  -- the two forms of the equation
  have key : ∀ (v' : Plane → ℝ) (pv' : Plane → Plane), IsH10 U v' pv' →
      ∀ (w : Plane → ℝ) (r : Plane → Plane), IsH10 U w r →
      ((∫ x in U, (⟪flux ρ k pv' x + v' x • (0 : Plane → Plane) x, r x⟫ +
          (⟪(0 : Plane → Plane) x, pv' x⟫ + α * v' x) * w x)) -
        ∫ x in U, (f x * w x - ⟪G x, r x⟫)) =
      (∫ x in U, ⟪flux ρ k (pV + pv') x, r x⟫) -
        ∫ x in U, ((q x - α * (V x + v' x)) * w x - ⟪g x, r x⟫) := by
    intro v' pv' hv' w r hw
    have a := integrable_inner (hc.memLp_flux hv'.gradMemLp) hw.gradMemLp
    have b := integrable_inner hFV hw.gradMemLp
    have c := integrable_inner hg hw.gradMemLp
    have d : Integrable (fun x => f x * w x) (volume.restrict U) := hf.integrable_mul hw.memLp
    have e : Integrable (fun x => α * v' x * w x) (volume.restrict U) :=
      (hv'.memLp.const_mul α).integrable_mul hw.memLp
    have l1 : ∫ x in U, (⟪flux ρ k pv' x + v' x • (0 : Plane → Plane) x, r x⟫ +
          (⟪(0 : Plane → Plane) x, pv' x⟫ + α * v' x) * w x) =
        (∫ x in U, ⟪flux ρ k pv' x, r x⟫) + ∫ x in U, α * v' x * w x := by
      rw [← integral_add a e]
      simp
    have cb : Integrable (fun x => ⟪g x, r x⟫ + ⟪flux ρ k pV x, r x⟫) (volume.restrict U) :=
      c.add b
    have l2 : ∫ x in U, (f x * w x - ⟪G x, r x⟫) = (∫ x in U, f x * w x) -
        ((∫ x in U, ⟪g x, r x⟫) + ∫ x in U, ⟪flux ρ k pV x, r x⟫) := by
      rw [← integral_add c b, ← integral_sub d cb]
      simp only [hGdef, inner_add_left]
    have l3 : ∫ x in U, ⟪flux ρ k (pV + pv') x, r x⟫ =
        (∫ x in U, ⟪flux ρ k pV x, r x⟫) + ∫ x in U, ⟪flux ρ k pv' x, r x⟫ := by
      rw [← integral_add b a]
      simp only [flux_add, inner_add_left]
    have de : Integrable (fun x => f x * w x - α * v' x * w x) (volume.restrict U) := d.sub e
    have l4 : ∫ x in U, ((q x - α * (V x + v' x)) * w x - ⟪g x, r x⟫) =
        ((∫ x in U, f x * w x) - ∫ x in U, α * v' x * w x) - ∫ x in U, ⟪g x, r x⟫ := by
      rw [← integral_sub d e, ← integral_sub de c]
      congr 1
      funext x
      simp only [hfdef]
      ring
    rw [l1, l2, l3, l4]
    ring
  have e1 : (fun x => V x + v x - V x) = v := by funext x; ring
  have e2 : (fun x => pV x + pv x - pV x) = pv := by funext x; exact add_sub_cancel_left _ _
  refine ⟨fun x => V x + v x, pV + pv, hV.add hv.toIsH1, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply]
    rwa [e1, e2]
  · intro φ hφ
    have h := key v pv hv φ (∇ φ) hφ.isH10
    rw [heq φ (∇ φ) hφ.isH10, sub_self] at h
    exact sub_eq_zero.1 h.symm
  · intro u' p' hd' heq'
    set v' : Plane → ℝ := fun x => u' x - V x with hv'def
    set pv' : Plane → Plane := fun x => p' x - pV x with hpv'def
    have eu : (fun x => V x + v' x) = u' := by funext x; simp only [hv'def]; ring
    have ep : pV + pv' = p' := by
      funext x
      exact add_sub_cancel (pV x) (p' x)
    have h := huniq v' pv' hd' fun φ hφ => by
      have h := key v' pv' hd' φ (∇ φ) hφ.isH10
      have hs := heq' φ hφ
      rw [ep] at h
      simp only [show ∀ x, V x + v' x = u' x from fun x => congrFun eu x] at h
      rw [hs, sub_self, sub_eq_zero] at h
      exact h
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with x hx
      simp only [hv'def] at hx
      linarith
    · filter_upwards [h.2] with x hx
      simp only [hpv'def] at hx
      rw [Pi.add_apply, ← hx, add_sub_cancel]

end PlanarDrift
