module

public import PlanarDrift.Proofs.Excess.Transfer.Defect
public import PlanarDrift.Proofs.Excess.Transfer.Extension
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.CorrectedTransfer`: Step 3 of Lemma 12.3, §12.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.Contraction (flux_sub)
open PlanarDrift.DualAux (defect_le_excess)

namespace PlanarDrift

namespace TransferPf

open Norms FluxDefect

lemma matVec_corrected (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) (p : Plane) :
    matVec (correctedFluxDefect V ρ k σ) p = matVec (fluxDefect V ρ k σ) p -
      (σ * ⨍ x in V, (ρ x - 1)) • p + (⨍ x in V, k x) • rot p := by
  rw [correctedFluxDefect, matVec_add, matVec_sub, matVec_smul, matVec_smul, matVec_one,
    matVec_rotMatrix]

variable {x : Plane} {s : ℝ}

/-- §12.3: the gradient and the flux of `ψ` are constant up to `C ε` in a weak norm. -/
lemma exists_affine_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (s σ b : ℝ) (ρ' k' : Plane → ℝ)
    (p : Plane) (ψ : Plane → ℝ) (Dψ : Plane → Plane), 0 < s → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ b →
    IsCoeff (openSquare x s) ρ' k' → IsH1 (openSquare x s) ψ Dψ →
    IsH10 (openSquare x s) (fun y => ψ y - ⟪p, y⟫) (fun y => Dψ y - p) →
    divNorm (1 / 10) x s (flux ρ' k' Dψ) ≤ ENNReal.ofReal (b * s) →
    negNorm (1 / 10) x s (fun y => flux ρ' k' Dψ y - σ • Dψ y) ≤ ENNReal.ofReal b →
    negNorm (1 / 10) x s (fun y => Dψ y - p) ≤ ENNReal.ofReal (C * b) ∧
      negNorm (1 / 10) x s (fun y => flux ρ' k' Dψ y - σ • p) ≤ ENNReal.ofReal (C * b) := by
  obtain ⟨C₁, h₁, H₁⟩ := TK.NormsSource.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₂, h₂, H₂⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨1 + 2 * (C₂ * (1 + C₁)), by positivity, ?_⟩
  intro x s σ b ρ' k' p ψ Dψ hs hσ hb hc hψ h0 hY hF
  have hO := isOpen_openSquare x s
  have mF := hc.memLp_flux hψ.gradMemLp
  have mG : MemLp (fun y => flux ρ' k' Dψ y - σ • Dψ y) 2 (volume.restrict (openSquare x s)) :=
    mF.sub (hψ.gradMemLp.const_smul σ)
  have mp := memLp_const_sq (z := x) (l := s) p
  obtain ⟨g, mg, g1, g2⟩ := H₁ x s (b * s) hs (by positivity) (flux ρ' k' Dψ) 0 mF MemLp.zero (by
    simpa only [divNorm, Pi.zero_apply, zero_mul, add_zero] using hY)
  have hg : negNorm (1 / 10) x s g ≤ ENNReal.ofReal (C₁ * b) :=
    (negNorm_le_posNorm hs _ (1 / 10) mg).trans
      (Contraction.cancel_side hs (g1.trans_eq (by rw [mul_assoc])))
  have hGg : negNorm (1 / 10) x s (fun y => (flux ρ' k' Dψ y - σ • Dψ y) - g y) ≤
      ENNReal.ofReal ((1 + C₁) * b) := by
    refine (negNorm_sub_le _ mG mg).trans ((add_le_add hF hg).trans ?_)
    rw [← ENNReal.ofReal_add hb (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have sol : IsWeakSol (openSquare x s) (fun _ => σ) 0
      (fun y => (flux ρ' k' Dψ y - σ • Dψ y) - g y)
      (fun y => (0 : Plane → ℝ) y - 0 * (ψ y - ⟪p, y⟫)) (fun y => Dψ y - p) := by
    intro φ hφ
    have hφ' := hφ.isH10
    have a1 := g2 φ _ hφ'
    simp only [Pi.zero_apply, zero_mul, add_zero] at a1
    have a2 := avg_grad_H10 hφ'
    have i1 := DirichletAux.integrable_inner mF hφ'.gradMemLp
    have i2 := DirichletAux.integrable_inner hψ.gradMemLp hφ'.gradMemLp
    have i3 := DirichletAux.integrable_inner mg hφ'.gradMemLp
    have i4 := DirichletAux.integrable_inner mp hφ'.gradMemLp
    have a3 : ∫ y in openSquare x s, ⟪p, ∇ φ y⟫ = 0 := by
      rw [integral_inner (integrable_sq hφ'.gradMemLp) p,
        Bg.H10MeanGrad.proof _ hO (Spaces.isBounded_openSquare x s) _ _ hφ', inner_zero_right]
    have e1 : ∀ y, ⟪flux (fun _ => σ) 0 (fun y => Dψ y - p) y, ∇ φ y⟫ =
        σ * ⟪Dψ y, ∇ φ y⟫ - σ * ⟪p, ∇ φ y⟫ := fun y => by
      simp only [flux, Pi.zero_apply, zero_smul, sub_zero, real_inner_smul_left, inner_sub_left]
      ring
    have e2 : ∀ y, ((0 : Plane → ℝ) y - 0 * (ψ y - ⟪p, y⟫)) * φ y -
        ⟪(flux ρ' k' Dψ y - σ • Dψ y) - g y, ∇ φ y⟫ =
        (σ * ⟪Dψ y, ∇ φ y⟫ - ⟪flux ρ' k' Dψ y, ∇ φ y⟫) + ⟪g y, ∇ φ y⟫ := fun y => by
      simp only [Pi.zero_apply, zero_mul, sub_zero, real_inner_smul_left, inner_sub_left]
      ring
    have i5 : Integrable (fun y => σ * ⟪Dψ y, ∇ φ y⟫ - ⟪flux ρ' k' Dψ y, ∇ φ y⟫)
        (volume.restrict (openSquare x s)) := (i2.const_mul σ).sub i1
    simp only [e1, e2]
    rw [integral_sub (i2.const_mul σ) (i4.const_mul σ), integral_const_mul, integral_const_mul, a3,
      integral_add i5 i3, integral_sub (i2.const_mul σ) i1,
      integral_const_mul, a1]
    ring
  have d1 := H₂ x s σ 0 hs hσ le_rfl _ 0 _ _ (mG.sub mg) MemLp.zero h0 sol
  have hz : negNorm (1 / 10) x s (0 : Plane → ℝ) = 0 := negNorm_zero (E := ℝ) _
  rw [hz, mul_zero, add_zero] at d1
  have d2 : negNorm (1 / 10) x s (fun y => Dψ y - p) ≤ ENNReal.ofReal (C₂ * (1 + C₁) * b) := by
    refine Contraction.cancel_side hs ((le_add_self.trans d1).trans ?_)
    refine (mul_le_mul_right hGg _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine ⟨d2.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · gcongr
    have : 0 < C₂ * (1 + C₁) := by positivity
    linarith
  · have e1 : (fun y => flux ρ' k' Dψ y - σ • p) =
        fun y => (flux ρ' k' Dψ y - σ • Dψ y) + σ • (Dψ y - p) := by
      funext y; rw [smul_sub]; abel
    have hσ0 : 0 ≤ σ := by linarith [hσ.1]
    rw [e1]
    refine (negNorm_add_le _ mG (h0.gradMemLp.const_smul σ)).trans ((add_le_add hF
      ((negNorm_const_smul_le hs _ σ _).trans ?_)).trans (b := ENNReal.ofReal b +
        ENNReal.ofReal (2 * (C₂ * (1 + C₁) * b))) ?_)
    · rw [Real.enorm_eq_ofReal hσ0, ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hσ.2) d2
    · rw [← ENNReal.ofReal_add hb (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- §12.3: the averages of the fluxes of `ψ` and `ψ'`, up to `C ε²`. -/
lemma exists_flux_difference : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      ∀ (p : Plane) (ψ ψ' : Plane → ℝ) (Dψ Dψ' : Plane → Plane), IsH1 (openSquare x s) ψ Dψ →
        IsWeakSol (openSquare x s) ρ k 0 0 Dψ →
        IsH10 (openSquare x s) (fun y => ψ y - ⟪p, y⟫) (fun y => Dψ y - p) →
        IsH1 (openSquare x s) ψ' Dψ' → IsWeakSol (openSquare x s) ρ' k' 0 0 Dψ' →
        IsH10 (openSquare x s) (fun y => ψ' y - ⟪p, y⟫) (fun y => Dψ' y - p) →
        ‖(⨍ y in openSquare x s, (flux ρ k Dψ y - σ • Dψ y)) -
            (⨍ y in openSquare x s, (flux ρ' k' Dψ' y - σ • Dψ' y)) -
            ((σ * ⨍ y in openSquare x s, (ρ y / ρ' y - 1)) • p -
              (⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y)) • rot p)‖ ≤
          C * ε ^ 2 * ‖p‖ := by
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := Excess.HarmonicTransfer.proof
  obtain ⟨D, hD, HD⟩ := exists_unit_excess
  obtain ⟨C₂, h₂, H₂⟩ := TK.Dual.proof
  obtain ⟨C₃, h₃, H₃⟩ := exists_affine_bounds
  obtain ⟨C₄, h₄, H₄⟩ := exists_average_mul
  obtain ⟨C₅, h₅, H₅⟩ := exists_rot_bound
  obtain ⟨C₆, h₆, H₆⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set A := C₃ * (2 * C)
  have hA : 0 < A := by positivity
  refine ⟨C₂ * D * (8 * C) + C₄ * (A * C₆) + C₄ * (C₅ * A * C₆),
    min (min ε₀ (1 / 2)) (min C⁻¹ D⁻¹), by positivity, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc p ψ ψ' Dψ Dψ' hψ hψs hψp hψ' hψs' hψp'
  have hε0 := hε.1
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := by simpa only [mem_Ioc, le_min_iff] using hε.2
  have hCε : C * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e3 hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have hDε : D * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e4 hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at this
  have hsub := unit_subset (x := x) hs
  have hO := isOpen_openSquare x s
  have hO3 := isOpen_openSquare x (3 * s)
  have hfin := Spaces.isFiniteMeasure_openSquare x s
  have hcf := h.long.isCoeff.mono hsub
  have hcf' := h.short.isCoeff.mono hsub
  have hb := ratio_mem hs e2 hc
  have hex := HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h
  obtain ⟨-, a2, a3, a4, a5⟩ := H ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e1⟩ hσ hs hsr h hc ψ Dψ hψ hψs
  -- the energy of `ψ`
  have z0 : avgEnergy (openSquare x s) ρ Dψ ≤ 2 * ‖p‖ := by
    refine affine_energy hs hcf hσ.2 hCε hψ hψs hψp ?_
    rw [Contraction.energyNorm_eq hs, mul_left_comm] at a4
    exact le_of_mul_le_mul_left a4 hs
  set P := ‖p‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg p
  have z1 : energyNorm (openSquare x s) ρ Dψ ≤ 2 * P * s := by
    rw [Contraction.energyNorm_eq hs]; nlinarith
  have z2 : C * ε * energyNorm (openSquare x s) ρ Dψ ≤ 2 * C * ε * P * s := by
    calc _ ≤ C * ε * (2 * P * s) := by gcongr
      _ = _ := by ring
  set b := 2 * C * ε * P with hbdef
  have hb0 : 0 ≤ b := by positivity
  have b2 := a2.trans (ENNReal.ofReal_le_ofReal z2)
  have b3 := Contraction.cancel_side hs (a3.trans (ENNReal.ofReal_le_ofReal z2))
  have hdiff : IsH10 (openSquare x s) (fun y => ψ y - ψ' y) (fun y => Dψ y - Dψ' y) :=
    (hψp.sub hψp').congr_ae (.of_forall fun y => by simp) (.of_forall fun y => by simp)
  -- the difference of the two solutions
  have w1 : energyNorm (openSquare x s) ρ' (fun y => Dψ y - Dψ' y) ≤ 2 * (b * s) := by
    refine (energyNorm_le_two hcf' hcf ((ae_restrict_mem hO.measurableSet).mono fun y hy => ?_)
      hdiff.gradMemLp).trans ?_
    · have q := rho_pos hO3 h.short (hsub hy)
      have q1 := (hb y hy).1
      rw [le_div_iff₀ q] at q1
      linarith
    · have := (a5 ψ' Dψ' hψ' hψs' hdiff).trans z2
      linarith
  have w2 : divNorm (1 / 10) x s (flux ρ' k' fun y => Dψ y - Dψ' y) ≤ ENNReal.ofReal (b * s) := by
    refine le_trans (le_of_eq ?_) b2
    refine iSup_congr fun φ => iSup_congr fun w => iSup_congr fun hφ => iSup_congr fun _ => ?_
    have q1 := Bg.WeakSolH10.proof _ ρ' k' 0 Dψ' 0 hO hcf' MemLp.zero MemLp.zero hψ'.gradMemLp
      hψs' φ w hφ
    simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at q1
    simp only [flux_sub, inner_sub_left]
    rw [integral_sub (DirichletAux.integrable_inner (hcf'.memLp_flux hψ.gradMemLp) hφ.gradMemLp)
      (DirichletAux.integrable_inner (hcf'.memLp_flux hψ'.gradMemLp) hφ.gradMemLp), q1, sub_zero]
  have w3 := (H₂ x s σ (D * ε) (b * s) ρ' k' hs hcf' hσ (by positivity) (by positivity) hex _ _
    hdiff.toIsH1 w2).1
  have mw : MemLp (fun y => flux ρ' k' (fun y => Dψ y - Dψ' y) y - σ • (Dψ y - Dψ' y)) 2
      (volume.restrict (openSquare x s)) :=
    (hcf'.memLp_flux hdiff.gradMemLp).sub (hdiff.gradMemLp.const_smul σ)
  have w4 : ‖⨍ y in openSquare x s, (flux ρ' k' (fun y => Dψ y - Dψ' y) y -
      σ • (Dψ y - Dψ' y))‖ ≤ C₂ * D * (8 * C) * ε ^ 2 * P := by
    refine norm_average_le hs (by positivity) mw (Contraction.cancel_side hs (w3.trans
      (ENNReal.ofReal_le_ofReal ?_)))
    calc _ ≤ C₂ * (D * ε) * (2 * (b * s) + 2 * (b * s)) := by gcongr; linarith
      _ = _ := by rw [hbdef]; ring
  -- the difference of the two fields
  obtain ⟨u1, u2⟩ := H₃ x s σ b ρ' k' p ψ Dψ hs hσ hb0 hcf' hψ hψp b2 b3
  obtain ⟨Dχ, Dκ, c1, c2, c3, c4, -⟩ := close_data hs h hc
  have pos : ∀ {f : Plane → ℝ} {q : Plane → Plane}, IsH1 (openSquare x s) f q →
      funNorm (1 / 10) x s f q ≤ ENNReal.ofReal ε →
      posNorm (1 / 10) x s f ≤ ENNReal.ofReal (C₆ * ε) := fun hf hn => by
    rw [ENNReal.ofReal_mul h₆.le]
    exact (H₆ x s hs _ _ hf).1.trans (by gcongr)
  have mfl := hcf'.memLp_flux hψ.gradMemLp
  have mp : ∀ q : Plane, MemLp (fun _ => q) 2 (volume.restrict (openSquare x s)) :=
    fun q => memLp_const q
  have mχ : ∀ {G : Plane → Plane}, MemLp G 2 (volume.restrict (openSquare x s)) →
      MemLp (fun y => (ρ y / ρ' y - 1) • G y) 2 (volume.restrict (openSquare x s)) := fun hG =>
    memLp_mul_of_bound c1.memLp.aestronglyMeasurable ((ae_restrict_mem hO.measurableSet).mono
      fun y hy => hc.sup_le y (Hoelder.openSquare_mono x (by linarith) hy)) hG
  have hκ : ContinuousOn (fun y => k y - ρ y / ρ' y * k' y) (openSquare x (3 * s)) :=
    (continuousOn_k hO3 h.long).sub ((continuousOn_quot h).mul (continuousOn_k hO3 h.short))
  obtain ⟨N, hN⟩ :=
      ((Spaces.isBounded_openSquare x s).isCompact_closure).exists_bound_of_continuousOn
    (hκ.mono (closure_square_subset x (by linarith)))
  have mκ : ∀ {G : Plane → Plane}, MemLp G 2 (volume.restrict (openSquare x s)) →
      MemLp (fun y => (k y - ρ y / ρ' y * k' y) • G y) 2 (volume.restrict (openSquare x s)) :=
    fun hG => memLp_mul_of_bound c2.memLp.aestronglyMeasurable
      ((ae_restrict_mem hO.measurableSet).mono fun y hy => hN y (subset_closure hy)) hG
  have mf1 : MemLp (fun y => flux ρ' k' Dψ y - σ • p) 2 (volume.restrict (openSquare x s)) :=
    mfl.sub (mp _)
  have mr : MemLp (fun y => rot (Dψ y - p)) 2 (volume.restrict (openSquare x s)) :=
    Norms.memLp_rot hψp.gradMemLp
  have v1 := H₄ x s (C₃ * b) (C₆ * ε) _ _ hs (by positivity) (by positivity) (mχ mf1) (pos c1 c3) u2
  have v2 := H₄ x s (C₅ * (C₃ * b)) (C₆ * ε) _ _ hs (by positivity) (by positivity) (mκ mr)
    (pos c2 c4) ((H₅ x s hs _).trans (by rw [ENNReal.ofReal_mul h₅.le]; gcongr))
  -- the identity
  have mL : MemLp (fun y => flux ρ k Dψ y - σ • Dψ y) 2 (volume.restrict (openSquare x s)) :=
    (hcf.memLp_flux hψ.gradMemLp).sub (hψ.gradMemLp.const_smul σ)
  have mS : MemLp (fun y => flux ρ' k' Dψ' y - σ • Dψ' y) 2 (volume.restrict (openSquare x s)) :=
    (hcf'.memLp_flux hψ'.gradMemLp).sub (hψ'.gradMemLp.const_smul σ)
  have key : (⨍ y in openSquare x s, (flux ρ k Dψ y - σ • Dψ y)) -
      (⨍ y in openSquare x s, (flux ρ' k' Dψ' y - σ • Dψ' y)) -
      ((σ * ⨍ y in openSquare x s, (ρ y / ρ' y - 1)) • p -
        (⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y)) • rot p) =
      (⨍ y in openSquare x s, (flux ρ' k' (fun y => Dψ y - Dψ' y) y - σ • (Dψ y - Dψ' y))) +
      (⨍ y in openSquare x s, (ρ y / ρ' y - 1) • (flux ρ' k' Dψ y - σ • p)) -
      ⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y) • rot (Dψ y - p) := by
    have t1 : (σ * ⨍ y in openSquare x s, (ρ y / ρ' y - 1)) • p =
        ⨍ y in openSquare x s, (ρ y / ρ' y - 1) • (σ • p) := by
      rw [average_smul_const, smul_smul, mul_comm]
    have t2 : (⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y)) • rot p =
        ⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y) • rot p := by
      rw [average_smul_const]
    have i : ∀ {G : Plane → Plane}, MemLp G 2 (volume.restrict (openSquare x s)) →
        Integrable G (volume.restrict (openSquare x s)) := fun hG => hG.integrable one_le_two
    have j1 : MemLp (fun y => (flux ρ k Dψ y - σ • Dψ y) - (flux ρ' k' Dψ' y - σ • Dψ' y)) 2
        (volume.restrict (openSquare x s)) := mL.sub mS
    have j2 : MemLp (fun y => (ρ y / ρ' y - 1) • (σ • p) - (k y - ρ y / ρ' y * k' y) • rot p) 2
        (volume.restrict (openSquare x s)) := (mχ (mp _)).sub (mκ (mp _))
    rw [t1, t2, ← avg_sub (i mL) (i mS), ← avg_sub (i (mχ (mp _))) (i (mκ (mp _))),
      ← avg_sub (i j1) (i j2), ← avg_add (i mw) (i (mχ mf1)),
      ← avg_sub ((i mw).fun_add (i (mχ mf1))) (i (mκ mr))]
    refine avg_congr ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    rw [flux_split (k := k) (k' := k') (rho_pos hO3 h.short (hsub hy)).ne', flux_sub,
      Spaces.rot_sub]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [key]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add w4 v1))
    v2)).trans (le_of_eq ?_)
  simp only [hbdef, A]
  ring

end TransferPf

open Norms FluxDefect TransferPf in
/-- §12.3: the corrected flux defects. -/
theorem Excess.CorrectedTransfer.proof : Excess.CorrectedTransfer.Stmt := by
  obtain ⟨C₁, ε₀, h₁, hε₀, H₁⟩ := exists_flux_difference
  obtain ⟨D, hD, HD⟩ := exists_unit_excess
  obtain ⟨C₂, h₂, H₂⟩ := exists_divergence_bounds
  refine ⟨4 * D + 3 * C₂ + (C₁ + 1 + D ^ 2 + 3 * C₂), min ε₀ D⁻¹, by positivity, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc hd
  have hε0 := hε.1
  obtain ⟨e1, e2⟩ := by simpa only [le_min_iff] using hε.2
  have hDε : D * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e2 hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at this
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hσ2 : |σ| ≤ 2 := by rw [abs_of_pos hσ0]; exact hσ.2
  have hsub := unit_subset (x := x) hs
  have hO := isOpen_openSquare x s
  have hO3 := isOpen_openSquare x (3 * s)
  have hfin := Spaces.isFiniteMeasure_openSquare x s
  have hcf := h.long.isCoeff.mono hsub
  have hcf' := h.short.isCoeff.mono hsub
  have hd' : defect (openSquare x s) ρ' k' σ ≤ ENNReal.ofReal (D * ε) :=
    (defect_le_excess x s ρ' k' σ).trans (HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h)
  obtain ⟨g1, g2, g3, g4⟩ := H₂ ε σ s r x β e e' ρ k ρ' k' hε0 hs hsr h hc
  constructor
  · intro p
    have a1 := (Excess.FluxDefectPair.proof x s hs ρ' k' σ (D * ε) hcf' hσ (by positivity) hd').1 p
    rw [matVec_corrected]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
    rw [norm_smul, norm_smul, Spaces.norm_rot, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc _ ≤ 2 * (1 + 1) * (D * ε) * ‖p‖ + 2 * (C₂ * ε) * ‖p‖ + C₂ * ε * ‖p‖ := by
          gcongr
          exact a1.trans (by gcongr)
      _ = (4 * D + 3 * C₂) * ε * ‖p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) hε0.le) (norm_nonneg p)
  · intro p
    obtain ⟨ψ, Dψ, hψ, hψp, hψs⟩ := exists_harmonic hcf (isH1_affine x s p)
    obtain ⟨ψ', Dψ', hψ', hψp', hψs'⟩ := exists_harmonic hcf' (isH1_affine x s p)
    have a0 := H₁ ε σ s r x β e e' ρ k ρ' k' ⟨hε0, e1⟩ hσ hs hsr h hc p ψ ψ' Dψ Dψ' hψ hψs hψp hψ'
      hψs' hψp'
    have a1 := Excess.FluxDefectAffine.proof x s hs ρ k σ ε hcf hσ hε0.le hd p ψ Dψ hψ hψs hψp
    have a2 := Excess.FluxDefectAffine.proof x s hs ρ' k' σ (D * ε) hcf' hσ (by positivity) hd' p ψ'
      Dψ' hψ' hψs' hψp'
    -- the averages of the densities and of the stream functions
    have cont : ∀ {f : Plane → ℝ}, ContinuousOn f (openSquare x (3 * s)) →
        Integrable f (volume.restrict (openSquare x s)) := fun hf =>
      (memLp_of_continuousOn (closure_square_subset x (by linarith)) hf 2).integrable one_le_two
    have cq := continuousOn_quot h
    have cr := continuousOn_rho hO3 h.long
    have cr' := continuousOn_rho hO3 h.short
    have ck := continuousOn_k hO3 h.long
    have ck' := continuousOn_k hO3 h.short
    have l1 : Integrable (fun y => ρ y - 1) (volume.restrict (openSquare x s)) :=
      cont (cr.sub continuousOn_const)
    have l2 : Integrable (fun y => ρ' y - 1) (volume.restrict (openSquare x s)) :=
      cont (cr'.sub continuousOn_const)
    have l3 : Integrable (fun y => ρ y / ρ' y - 1) (volume.restrict (openSquare x s)) :=
      cont (cq.sub continuousOn_const)
    have l4 : Integrable (fun y => (ρ y / ρ' y - 1) * (ρ' y - 1))
        (volume.restrict (openSquare x s)) :=
      cont ((cq.sub continuousOn_const).mul (cr'.sub continuousOn_const))
    have l5 : Integrable (fun y => k y - ρ y / ρ' y * k' y) (volume.restrict (openSquare x s)) :=
      cont (ck.sub (cq.mul ck'))
    have l6 : Integrable (fun y => (ρ y / ρ' y - 1) * k' y) (volume.restrict (openSquare x s)) :=
      cont ((cq.sub continuousOn_const).mul ck')
    have b1 : (⨍ y in openSquare x s, (ρ y - 1)) - ⨍ y in openSquare x s, (ρ' y - 1) =
        (⨍ y in openSquare x s, (ρ y / ρ' y - 1)) +
          ⨍ y in openSquare x s, (ρ y / ρ' y - 1) * (ρ' y - 1) := by
      rw [← avg_sub l1 l2, ← avg_add l3 l4]
      refine avg_congr ?_
      filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
      have q := (rho_pos hO3 h.short (hsub hy)).ne'
      field_simp
      ring
    have b2 : (⨍ y in openSquare x s, k y) - ⨍ y in openSquare x s, k' y =
        (⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y)) +
          ⨍ y in openSquare x s, (ρ y / ρ' y - 1) * k' y := by
      rw [← avg_sub (cont ck) (cont ck'), ← avg_add l5 l6]
      exact avg_congr (.of_forall fun y => by ring)
    rw [matVec_sub, matVec_corrected, matVec_corrected]
    set F := ⨍ y in openSquare x s, (flux ρ k Dψ y - σ • Dψ y)
    set F' := ⨍ y in openSquare x s, (flux ρ' k' Dψ' y - σ • Dψ' y)
    set M := matVec (fluxDefect (openSquare x s) ρ k σ) p
    set M' := matVec (fluxDefect (openSquare x s) ρ' k' σ) p
    set X := ⨍ y in openSquare x s, (ρ y / ρ' y - 1)
    set Y := ⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y)
    set X' := ⨍ y in openSquare x s, (ρ y / ρ' y - 1) * (ρ' y - 1)
    set Y' := ⨍ y in openSquare x s, (ρ y / ρ' y - 1) * k' y
    have key : M - (σ * ⨍ y in openSquare x s, (ρ y - 1)) • p +
        (⨍ y in openSquare x s, k y) • rot p -
        (M' - (σ * ⨍ y in openSquare x s, (ρ' y - 1)) • p +
          (⨍ y in openSquare x s, k' y) • rot p) =
        (F - F' - ((σ * X) • p - Y • rot p)) - (F - M) + (F' - M') - (σ * X') • p + Y' • rot p := by
      rw [show (⨍ y in openSquare x s, (ρ y - 1)) = (⨍ y in openSquare x s, (ρ' y - 1)) + (X + X')
        by linarith, show (⨍ y in openSquare x s, k y) = (⨍ y in openSquare x s, k' y) + (Y + Y')
        by linarith]
      module
    rw [key]
    have n1 : ‖(σ * X') • p‖ ≤ 2 * (C₂ * ε ^ 2) * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]; gcongr
    have n2 : ‖Y' • rot p‖ ≤ C₂ * ε ^ 2 * ‖p‖ := by
      rw [norm_smul, Spaces.norm_rot, Real.norm_eq_abs]; gcongr
    refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a0 a1)) a2)) n1))
      n2)).trans ?_
    calc _ = (C₁ + 1 + D ^ 2 + 3 * C₂) * ε ^ 2 * ‖p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) (sq_nonneg ε)) (norm_nonneg p)

end PlanarDrift
