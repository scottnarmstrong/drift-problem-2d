module

public import PlanarDrift.Proofs.Excess.Transfer.Harmonic
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Excess.FluxDefect.Pair
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.DefectTransfer`: Step 2 of Lemma 12.3, conclusion, §12.3, with the identities
(12.19) and (12.20). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
open PlanarDrift.Contraction (average_mul avgEnergy_sq avgEnergy_nonneg)
open PlanarDrift.DualAux (defect_le_excess)

namespace PlanarDrift

namespace TransferPf

open Norms FluxDefect

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ}

/-- The harmonic function with given boundary values. -/
lemma exists_harmonic (hc : IsCoeff (openSquare z l) ρ k) {V : Plane → ℝ} {DV : Plane → Plane}
    (hV : IsH1 (openSquare z l) V DV) : ∃ (u : Plane → ℝ) (Du : Plane → Plane),
      IsH1 (openSquare z l) u Du ∧ IsH10 (openSquare z l) (fun x => u x - V x)
        (fun x => Du x - DV x) ∧ IsWeakSol (openSquare z l) ρ k 0 0 Du := by
  obtain ⟨u, Du, h1, h2, h3, -⟩ := Bg.Dirichlet.proof _ ρ k 0 (isOpen_openSquare z l)
    (Spaces.isBounded_openSquare z l) hc le_rfl V DV hV 0 0 MemLp.zero MemLp.zero
  refine ⟨u, Du, h1, h2, fun φ hφ => (h3 φ hφ).trans ?_⟩
  simp

lemma avgEnergy_smul_le (hc : IsCoeff (openSquare z l) ρ k) {f : Plane → ℝ} {q : Plane → Plane}
    {c : ℝ} (hc0 : 0 ≤ c) (hf : ∀ x ∈ openSquare z l, |f x| ≤ c)
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hfq : MemLp (fun x => f x • q x) 2 (volume.restrict (openSquare z l))) :
    avgEnergy (openSquare z l) ρ (fun x => f x • q x) ≤ c * avgEnergy (openSquare z l) ρ q := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hc0 (avgEnergy_nonneg _ _ _)) |>.2
  rw [mul_pow, avgEnergy_sq hc, avgEnergy_sq hc, ← average_mul]
  refine Contraction.average_mono (integrable_rho_sq hc hfq) ((integrable_rho_sq hc hq).const_mul _)
    ?_
  filter_upwards [ae_pos hc, ae_restrict_mem (isOpen_openSquare z l).measurableSet] with x h1 h2
  have h3 : ‖f x • q x‖ ^ 2 ≤ c ^ 2 * ‖q x‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    gcongr
    exact hf x h2
  calc ρ x * ‖f x • q x‖ ^ 2 ≤ ρ x * (c ^ 2 * ‖q x‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The triangle inequality for the energy. -/
lemma avgEnergy_le_add (hc : IsCoeff (openSquare z l) ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l))) :
    avgEnergy (openSquare z l) ρ q ≤
      avgEnergy (openSquare z l) ρ p + avgEnergy (openSquare z l) ρ fun x => p x - q x := by
  have hd : MemLp (fun x => q x - p x) 2 (volume.restrict (openSquare z l)) := hq.sub hp
  have e0 : avgEnergy (openSquare z l) ρ (fun x => p x - q x) =
      avgEnergy (openSquare z l) ρ fun x => q x - p x := by
    simp only [avgEnergy, norm_sub_rev]
  rw [e0]
  set a := avgEnergy (openSquare z l) ρ p
  set b := avgEnergy (openSquare z l) ρ fun x => q x - p x
  have ha : 0 ≤ a := avgEnergy_nonneg _ _ _
  have hb : 0 ≤ b := avgEnergy_nonneg _ _ _
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg ha hb) |>.2
  have h1 := avg_rho_inner_le hc hp hd
  have e : ∀ x, ρ x * ‖q x‖ ^ 2 =
      (ρ x * ‖p x‖ ^ 2 + 2 * (ρ x * ⟪p x, q x - p x⟫)) + ρ x * ‖q x - p x‖ ^ 2 := fun x => by
    have := norm_add_sq_real (p x) (q x - p x)
    rw [add_sub_cancel] at this
    rw [this]; ring
  have i1 := integrable_rho_sq hc hp
  have i2 := (integrable_rho_inner hc hp hd).const_mul 2
  rw [avgEnergy_sq hc]
  simp only [e]
  rw [avg_add (i1.fun_add i2) (integrable_rho_sq hc hd), avg_add i1 i2, average_mul,
    ← avgEnergy_sq hc p, ← avgEnergy_sq hc]
  nlinarith

/-- (12.19), §12.3. -/
lemma adjoint_identity (hc : IsCoeff (openSquare z l) ρ k) {p : Plane} {v w ψ : Plane → ℝ}
    {Dv Dw Dψ : Plane → Plane} (hv : IsH1 (openSquare z l) v Dv)
    (hvs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) (hw : IsH1 (openSquare z l) w Dw)
    (hws : IsWeakSol (openSquare z l) ρ (-k) 0 0 Dw) (hψ : IsH1 (openSquare z l) ψ Dψ)
    (hψs : IsWeakSol (openSquare z l) ρ k 0 0 Dψ)
    (h1 : IsH10 (openSquare z l) (fun x => v x - w x) fun x => Dv x - Dw x)
    (h2 : IsH10 (openSquare z l) (fun x => ψ x - ⟪p, x⟫) fun x => Dψ x - p) :
    ⟪p, ⨍ x in openSquare z l, flux ρ (-k) Dw x⟫ + ⟪p, ⨍ x in openSquare z l, flux ρ k Dv x⟫ =
      2 * ⨍ x in openSquare z l, ρ x * ⟪Dψ x, Dv x⟫ := by
  have hW := Bg.WeakSolH10.proof
  have hc' := isCoeff_neg hc
  have mv := memLp_flux hc hv.gradMemLp
  have mw := memLp_flux hc' hw.gradMemLp
  have mψ := memLp_flux hc hψ.gradMemLp
  have mp := memLp_const_sq (z := z) (l := l) p
  have a1 := avg_flux_H10 hW hc' hw.gradMemLp hws h2
  have a2 := avg_flux_H10 hW hc hv.gradMemLp hvs h2
  have a3 := avg_flux_H10 hW hc hψ.gradMemLp hψs h1
  simp only [inner_sub_right] at a1 a2 a3
  rw [avg_sub (DirichletAux.integrable_inner mw hψ.gradMemLp)
    (DirichletAux.integrable_inner mw mp)] at a1
  rw [avg_sub (DirichletAux.integrable_inner mv hψ.gradMemLp)
    (DirichletAux.integrable_inner mv mp)] at a2
  rw [avg_sub (DirichletAux.integrable_inner mψ hv.gradMemLp)
    (DirichletAux.integrable_inner mψ hw.gradMemLp)] at a3
  have b1 : ∀ x, ⟪flux ρ (-k) Dw x, p⟫ = ⟪p, flux ρ (-k) Dw x⟫ := fun x => real_inner_comm _ _
  have b2 : ∀ x, ⟪flux ρ k Dv x, p⟫ = ⟪p, flux ρ k Dv x⟫ := fun x => real_inner_comm _ _
  simp only [b1, avg_inner p (integrable_sq mw)] at a1
  simp only [b2, avg_inner p (integrable_sq mv)] at a2
  simp only [inner_flux_comm Dψ Dw] at a3
  have a4 : (⨍ x in openSquare z l, ⟪flux ρ k Dψ x, Dv x⟫) +
      ⨍ x in openSquare z l, ⟪flux ρ k Dv x, Dψ x⟫ =
      2 * ⨍ x in openSquare z l, ρ x * ⟪Dψ x, Dv x⟫ := by
    rw [← avg_add (DirichletAux.integrable_inner mψ hv.gradMemLp)
      (DirichletAux.integrable_inner mv hψ.gradMemLp), ← average_mul]
    refine avg_congr (.of_forall fun x => ?_)
    simp only [inner_flux]
    rw [real_inner_comm (Dψ x) (Dv x), Spaces.inner_rot_comm (Dv x) (Dψ x)]
    ring
  linarith

/-- `Excess.HarmonicTransfer` for averages: (12.18) and (12.21). -/
lemma harmonic_avg : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare x s) v Dv →
        IsWeakSol (openSquare x s) ρ k 0 0 Dv →
        ‖⨍ y in openSquare x s, (flux ρ k Dv y - σ • Dv y)‖ ≤
            C * ε * avgEnergy (openSquare x s) ρ Dv ∧
          ∀ (v' : Plane → ℝ) (Dv' : Plane → Plane), IsH1 (openSquare x s) v' Dv' →
            IsWeakSol (openSquare x s) ρ' k' 0 0 Dv' →
            IsH10 (openSquare x s) (fun y => v y - v' y) (fun y => Dv y - Dv' y) →
            avgEnergy (openSquare x s) ρ (fun y => Dv y - Dv' y) ≤
              C * ε * avgEnergy (openSquare x s) ρ Dv := by
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := Excess.HarmonicTransfer.proof
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc v Dv hv hsol
  obtain ⟨-, -, -, h4, h5⟩ := H ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc v Dv hv hsol
  refine ⟨?_, fun v' Dv' hv' hsol' hw => ?_⟩
  · rw [Contraction.energyNorm_eq hs, mul_left_comm] at h4
    exact le_of_mul_le_mul_left h4 hs
  · have := h5 v' Dv' hv' hsol' hw
    rw [Contraction.energyNorm_eq hs, Contraction.energyNorm_eq hs, mul_left_comm] at this
    exact le_of_mul_le_mul_left this hs

/-- §12.3: the energy of the harmonic function with affine boundary values. -/
lemma affine_energy (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {σ a : ℝ} (hσ : σ ≤ 2)
    (ha : a ≤ 1) {p : Plane} {ψ : Plane → ℝ} {Dψ : Plane → Plane}
    (hψ : IsH1 (openSquare z l) ψ Dψ) (hψs : IsWeakSol (openSquare z l) ρ k 0 0 Dψ)
    (h0 : IsH10 (openSquare z l) (fun x => ψ x - ⟪p, x⟫) fun x => Dψ x - p)
    (h : ‖⨍ y in openSquare z l, (flux ρ k Dψ y - σ • Dψ y)‖ ≤
      a * avgEnergy (openSquare z l) ρ Dψ) :
    avgEnergy (openSquare z l) ρ Dψ ≤ 2 * ‖p‖ := by
  have mψ := memLp_flux hc hψ.gradMemLp
  have mp := memLp_const_sq (z := z) (l := l) p
  set Z := avgEnergy (openSquare z l) ρ Dψ with hZ
  have hZ0 : 0 ≤ Z := avgEnergy_nonneg _ _ _
  have a1 := avg_flux_H10 Bg.WeakSolH10.proof hc hψ.gradMemLp hψs h0
  simp only [inner_sub_right, DirichletAux.inner_flux_self] at a1
  rw [avg_sub (integrable_rho_sq hc hψ.gradMemLp) (DirichletAux.integrable_inner mψ mp),
    ← avgEnergy_sq hc] at a1
  have b2 : ∀ x, ⟪flux ρ k Dψ x, p⟫ = ⟪p, flux ρ k Dψ x⟫ := fun x => real_inner_comm _ _
  simp only [b2, avg_inner p (integrable_sq mψ)] at a1
  have a2 : ⨍ x in openSquare z l, Dψ x = p := by
    have := avg_grad_H10 h0
    rw [avg_sub (integrable_sq hψ.gradMemLp) (integrable_sq mp), avg_const hl] at this
    exact sub_eq_zero.1 this
  rw [(avg_flux hc σ hψ.gradMemLp).2, a2] at h
  have a3 := (real_inner_le_norm p ((⨍ x in openSquare z l, flux ρ k Dψ x) - σ • p)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg p))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at a3
  have a4 : Z ^ 2 ≤ 2 * ‖p‖ ^ 2 + ‖p‖ * Z := by
    have : ‖p‖ * (a * Z) ≤ ‖p‖ * (1 * Z) := by gcongr
    nlinarith [sq_nonneg ‖p‖]
  by_contra! h5
  nlinarith [norm_nonneg p]

end TransferPf

open Norms FluxDefect TransferPf in
/-- §12.3: `ℰ₀(I; 𝐚, σ) ≤ C ε`. -/
theorem Excess.DefectTransfer.proof : Excess.DefectTransfer.Stmt := by
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := harmonic_avg
  obtain ⟨D, hD, HD⟩ := exists_unit_excess
  set B := 13 * C + 64 + 12 * D
  have hB : 0 < B := by positivity
  refine ⟨2 * B, min (min ε₀ (1 / 2)) C⁻¹, by positivity, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc
  have hε0 := hε.1
  obtain ⟨⟨e1, e2⟩, e3⟩ := by simpa only [mem_Ioc, le_min_iff] using hε.2
  have hCε : C * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e3 hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hsub := unit_subset (x := x) hs
  have hO := isOpen_openSquare x s
  have hO3 := isOpen_openSquare x (3 * s)
  have hcf := h.long.isCoeff.mono hsub
  have hcf' := h.short.isCoeff.mono hsub
  have H' := H ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e1⟩ hσ hs hsr h hc
  have hb := ratio_mem hs e2 hc
  have hde' : defect (openSquare x s) ρ' k' σ ≤ ENNReal.ofReal (D * ε) :=
    (defect_le_excess x s ρ' k' σ).trans (HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h)
  have hde'' : defect (openSquare x s) ρ' (-k') σ ≤ ENNReal.ofReal (D * ε) := by
    rwa [Coarse.defect_neg]
  -- the energies for the two densities
  have hZ' : ∀ {p : Plane → Plane}, MemLp p 2 (volume.restrict (openSquare x s)) →
      avgEnergy (openSquare x s) ρ' p ≤ 2 * avgEnergy (openSquare x s) ρ p := fun hp => by
    have h1 := energyNorm_le_two hcf' hcf ((ae_restrict_mem hO.measurableSet).mono fun y hy => by
      have p := rho_pos hO3 h.short (hsub hy)
      have b1 := (hb y hy).1
      rw [le_div_iff₀ p] at b1
      linarith) hp
    rw [Contraction.energyNorm_eq hs, Contraction.energyNorm_eq hs, mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hs
  have key : ∀ k'', k'' = k ∨ k'' = -k → ∀ v p, IsH1 (openSquare x s) v p →
      IsWeakSol (openSquare x s) ρ k'' 0 0 p →
      ‖⨍ y in openSquare x s, (flux ρ k'' p y - σ • p y)‖ ≤
        B * ε * avgEnergy (openSquare x s) ρ p := by
    rintro k'' (rfl | rfl) w Dw hw hws
    · refine (H' w Dw hw hws).1.trans ?_
      have := avgEnergy_nonneg (openSquare x s) ρ Dw
      gcongr
      simp only [B]; linarith
    obtain ⟨v, Dv, hv, hvw, hvs⟩ := exists_harmonic hcf hw
    obtain ⟨v', Dv', hv', hvw', hvs'⟩ := exists_harmonic hcf' hw
    obtain ⟨w', Dw', hw', hww', hws'⟩ := exists_harmonic hcf'.neg hw
    have hZs := Excess.SameEnergy.proof x s hs ρ k hcf v w Dv Dw hv hvs hw hws hvw
    rw [← hZs]
    set Z := avgEnergy (openSquare x s) ρ Dv with hZdef
    have hZ0 : 0 ≤ Z := avgEnergy_nonneg _ _ _
    refine norm_le_of_inner (by positivity) fun p => ?_
    -- it suffices to bound the pairing from above
    suffices hs1 : ∀ p : Plane, ⟪p, ⨍ y in openSquare x s, (flux ρ (-k) Dw y - σ • Dw y)⟫ ≤
        B * ε * Z * ‖p‖ by
      rw [real_inner_comm, abs_le]
      have a1 := hs1 (-p)
      rw [inner_neg_left, norm_neg] at a1
      exact ⟨by linarith, hs1 p⟩
    clear p
    intro p
    obtain ⟨ψ, Dψ, hψ, hψp, hψs⟩ := exists_harmonic hcf (isH1_affine x s p)
    obtain ⟨ψ', Dψ', hψ', hψp', hψs'⟩ := exists_harmonic hcf' (isH1_affine x s p)
    -- the average gradients
    have grad : ∀ {u : Plane → ℝ} {Du : Plane → Plane}, IsH1 (openSquare x s) u Du →
        IsH10 (openSquare x s) (fun y => u y - w y) (fun y => Du y - Dw y) →
        ⨍ y in openSquare x s, Du y = ⨍ y in openSquare x s, Dw y := fun hu h0 => by
      have := avg_grad_H10 h0
      rw [avg_sub (integrable_sq hu.gradMemLp) (integrable_sq hw.gradMemLp)] at this
      exact sub_eq_zero.1 this
    set m := ⨍ y in openSquare x s, Dw y with hm
    have id1 := adjoint_identity hcf hv hvs hw hws hψ hψs hvw hψp
    have diff : ∀ {u₁ u₂ u₀ : Plane → ℝ} {D₁ D₂ D₀ : Plane → Plane},
        IsH10 (openSquare x s) (fun y => u₁ y - u₀ y) (fun y => D₁ y - D₀ y) →
        IsH10 (openSquare x s) (fun y => u₂ y - u₀ y) (fun y => D₂ y - D₀ y) →
        IsH10 (openSquare x s) (fun y => u₁ y - u₂ y) (fun y => D₁ y - D₂ y) := fun h1 h2 =>
      (h1.sub h2).congr_ae (.of_forall fun y => by simp) (.of_forall fun y => by simp)
    have id2 := adjoint_identity hcf' hv' hvs' hw' hws' hψ' hψs' (diff hvw' hww') hψp'
    -- the energies
    have z1 := (H' v Dv hv hvs).2 v' Dv' hv' hvs' (diff hvw hvw')
    have z2 := (H' ψ Dψ hψ hψs).2 ψ' Dψ' hψ' hψs' (diff hψp hψp')
    have z3 := affine_energy hs hcf hσ.2 hCε hψ hψs hψp (H' ψ Dψ hψ hψs).1
    have z4 : avgEnergy (openSquare x s) ρ Dv' ≤ 2 * Z := by
      have := avgEnergy_le_add hcf hv.gradMemLp hv'.gradMemLp
      have : C * ε * Z ≤ 1 * Z := by gcongr
      linarith
    have z2' : avgEnergy (openSquare x s) ρ (fun y => Dψ y - Dψ' y) ≤ C * ε * (2 * ‖p‖) :=
      z2.trans (by gcongr)
    have z5 : avgEnergy (openSquare x s) ρ Dψ' ≤ 4 * ‖p‖ := by
      have := avgEnergy_le_add hcf hψ.gradMemLp hψ'.gradMemLp
      have : C * ε * (2 * ‖p‖) ≤ 1 * (2 * ‖p‖) := by gcongr
      linarith
    have z6 : avgEnergy (openSquare x s) ρ' Dv' ≤ 4 * Z := (hZ' hv'.gradMemLp).trans (by linarith)
    have z7 : avgEnergy (openSquare x s) ρ' Dψ' ≤ 8 * ‖p‖ :=
      (hZ' hψ'.gradMemLp).trans (by linarith)
    have z8 := Excess.SameEnergy.proof x s hs ρ' k' hcf' v' w' Dv' Dw' hv' hvs' hw' hws'
      (diff hvw' hww')
    -- the right sides
    have mf : MemLp (fun y => (ρ y / ρ' y - 1) • Dv' y) 2 (volume.restrict (openSquare x s)) := by
      obtain ⟨Dχ, -, c1, -⟩ := close_data hs h hc
      exact memLp_mul_of_bound c1.memLp.aestronglyMeasurable
        ((ae_restrict_mem hO.measurableSet).mono fun y hy =>
          hc.sup_le y (Hoelder.openSquare_mono x (by linarith) hy)) hv'.gradMemLp
    have md1 : MemLp (fun y => Dψ y - Dψ' y) 2 (volume.restrict (openSquare x s)) :=
      hψ.gradMemLp.sub hψ'.gradMemLp
    have md2 : MemLp (fun y => Dv y - Dv' y) 2 (volume.restrict (openSquare x s)) :=
      hv.gradMemLp.sub hv'.gradMemLp
    have r1 : ⨍ y in openSquare x s, ρ y * ⟪Dψ y - Dψ' y, Dv y⟫ ≤ C * ε * (2 * ‖p‖) * Z :=
      (avg_rho_inner_le hcf md1 hv.gradMemLp).trans (by gcongr)
    have r2 : ⨍ y in openSquare x s, ρ y * ⟪Dψ' y, Dv y - Dv' y⟫ ≤ 4 * ‖p‖ * (C * ε * Z) :=
      (avg_rho_inner_le hcf hψ'.gradMemLp md2).trans
        (mul_le_mul z5 z1 (avgEnergy_nonneg _ _ _) (by positivity))
    have r3 : ⨍ y in openSquare x s, ρ' y * ⟪Dψ' y, (ρ y / ρ' y - 1) • Dv' y⟫ ≤
        8 * ‖p‖ * (ε * (4 * Z)) :=
      (avg_rho_inner_le hcf' hψ'.gradMemLp mf).trans (mul_le_mul z7
        ((avgEnergy_smul_le hcf' hε0.le (fun y hy =>
          hc.sup_le y (Hoelder.openSquare_mono x (by linarith) hy)) hv'.gradMemLp mf).trans
              (by gcongr))
        (avgEnergy_nonneg _ _ _) (by positivity))
    have r4 : ⨍ y in openSquare x s, ρ y * ⟪Dψ y, Dv y⟫ =
        (⨍ y in openSquare x s, ρ y * ⟪Dψ y - Dψ' y, Dv y⟫) +
        (⨍ y in openSquare x s, ρ y * ⟪Dψ' y, Dv y - Dv' y⟫) +
        (⨍ y in openSquare x s, ρ' y * ⟪Dψ' y, (ρ y / ρ' y - 1) • Dv' y⟫) +
        ⨍ y in openSquare x s, ρ' y * ⟪Dψ' y, Dv' y⟫ := by
      have i1 := integrable_rho_inner hcf md1 hv.gradMemLp
      have i2 := integrable_rho_inner hcf hψ'.gradMemLp md2
      have i3 := integrable_rho_inner hcf' hψ'.gradMemLp mf
      have i4 := integrable_rho_inner hcf' hψ'.gradMemLp hv'.gradMemLp
      rw [← avg_add i1 i2, ← avg_add (i1.fun_add i2) i3, ← avg_add ((i1.fun_add i2).fun_add i3) i4]
      refine avg_congr ?_
      filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
      have p := (rho_pos hO3 h.short (hsub hy)).ne'
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_right]
      field_simp
      ring
    -- the short gauge
    have s1 := flux_le TK.FluxGradient.proof hs hσ0 (by positivity) hcf' hde' hv' hvs'
    have s2 := flux_le TK.FluxGradient.proof hs hσ0 (by positivity) hcf'.neg hde'' hw' hws'
    rw [← z8] at s2
    have s0 : √σ * (D * ε) * avgEnergy (openSquare x s) ρ' Dv' ≤ 3 / 2 * (D * ε) * (4 * Z) := by
      have := sqrt_le_two hσ
      have := avgEnergy_nonneg (openSquare x s) ρ' Dv'
      gcongr
    have s3 := (H' v Dv hv hvs).1
    rw [(avg_flux hcf' σ hv'.gradMemLp).2, grad hv' hvw'] at s1
    rw [(avg_flux hcf'.neg σ hw'.gradMemLp).2, grad hw' hww'] at s2
    rw [(avg_flux hcf σ hv.gradMemLp).2, grad hv hvw] at s3
    rw [(avg_flux hcf.neg σ hw.gradMemLp).2, ← hm]
    have t1 := (real_inner_le_norm p _).trans
      (mul_le_mul_of_nonneg_left (s1.trans s0) (norm_nonneg p))
    have t2 := (real_inner_le_norm p _).trans
      (mul_le_mul_of_nonneg_left (s2.trans s0) (norm_nonneg p))
    have t3 := (neg_le_abs _).trans ((abs_real_inner_le_norm p _).trans
      (mul_le_mul_of_nonneg_left s3 (norm_nonneg p)))
    rw [inner_sub_right] at t1 t2 t3 ⊢
    have fin : B * ε * Z * ‖p‖ = 2 * (C * ε * (2 * ‖p‖) * Z) + 2 * (4 * ‖p‖ * (C * ε * Z)) +
        2 * (8 * ‖p‖ * (ε * (4 * Z))) + 2 * (‖p‖ * (3 / 2 * (D * ε) * (4 * Z))) +
        ‖p‖ * (C * ε * Z) := by simp only [B]; ring
    rw [fin]
    linarith
  refine (TK.DefectSharp.proof x s σ (B * ε) ρ k hs hσ0 hcf (by positivity) key).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 1 / 2 ≤ √σ := Real.le_sqrt_of_sq_le (by linarith [hσ.1])
  rw [div_le_iff₀ (by linarith)]
  have : 0 < B * ε := by positivity
  nlinarith

end PlanarDrift
