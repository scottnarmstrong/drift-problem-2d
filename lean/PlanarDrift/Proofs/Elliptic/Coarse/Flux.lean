module

public import PlanarDrift.Proofs.Elliptic.Coarse.Energy

/-! Targets `TK.FluxGradient` ((3.11), §3.3) and `TK.DefectSharp` (§6.2, proof
§6.2) of `Statements/Elliptic/Coarse.lean`, both from the pairs of solutions. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient
open PlanarDrift.Contraction (avgEnergy_nonneg avgEnergy_sq)

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l σ : ℝ}

/-- The inequality of Cauchy and Schwarz with the weight `ρ`. -/
theorem average_inner_le (hc : IsCoeff V ρ k) {q w : Plane → Plane}
    (hq : MemLp q 2 (volume.restrict V)) (hw : MemLp w 2 (volume.restrict V)) :
    ⨍ x in V, ρ x * ⟪q x, w x⟫ ≤ avgEnergy V ρ q * avgEnergy V ρ w := by
  obtain ⟨M, -, hb⟩ := exists_bound hc
  have h1 := memLp_mul_of_bound (aesm_sqrt hc) (hb.mono fun x hx => hx.2.1) hq
  have h2 := memLp_mul_of_bound (aesm_sqrt hc) (hb.mono fun x hx => hx.2.1) hw
  have h3 := real_inner_le_norm (h1.toLp _) (h2.toLp _)
  have e1 : ⟪h1.toLp _, h2.toLp _⟫ = ∫ x in V, ρ x * ⟪q x, w x⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, ae_pos hc] with x a b hx
    rw [a, b, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hx.le]
  have e2 : ∀ {f : Plane → Plane} (hf : MemLp (fun x => √(ρ x) • f x) 2 (volume.restrict V)),
      ‖hf.toLp _‖ = √(∫ x in V, ρ x * ‖f x‖ ^ 2) := fun {f} hf => by
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp _)), norm_toLp_sq]
    congr 1
    refine integral_congr_ae ((ae_pos hc).mono fun x hx => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx.le]
  rw [e1, e2 h1, e2 h2] at h3
  rw [avgEnergy, avgEnergy, setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- One of the two halves of the sharpness, for `q = +σp`. -/
theorem form_le_of_flux {B : ℝ} (hl : 0 < l) (hσ : 0 < σ) (hc : IsCoeff (openSquare z l) ρ k)
    (h : ∀ v p, IsH1 (openSquare z l) v p → IsWeakSol (openSquare z l) ρ (-k) 0 0 p →
      ‖⨍ x in openSquare z l, (flux ρ (-k) p x - σ • p x)‖ ≤ B * avgEnergy (openSquare z l) ρ p)
    {e : Plane} (he : ‖e‖ = 1) :
    √(coarseForm (openSquare z l) ρ k ((√σ)⁻¹ • e) (√σ • e) - 2) ≤ max (B / √σ) 0 := by
  have hs := Real.sqrt_pos.2 hσ
  have hss : √σ * √σ = σ := Real.mul_self_sqrt hσ.le
  set p₀ : Plane := (√σ)⁻¹ • e with hp
  have hpn : ‖p₀‖ = (√σ)⁻¹ := by
    rw [hp, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have hpσ : √σ • e = σ • p₀ := by
    rw [hp, smul_smul]; congr 1; field_simp; rw [sq, hss]
  obtain ⟨u, w, φ, Du, Dw, Dφ, hP⟩ := TK.PairExists.proof z l σ ρ k hl hσ hc p₀
  obtain ⟨h1, -, h3, -⟩ := TK.PairIdentities.proof z l σ ρ k hl hσ hc _ _ _ _ _ _ _ hP
  have h4 := (h1 w Dw hP.isH1_right).1
  have mw := hP.isH1_right.gradMemLp
  have h5 : ⨍ x in openSquare z l, ⟪flux ρ (-k) Dw x, Dφ x⟫ = 0 := by
    rw [setAverage_eq, weakSol_h10 hc.neg (Norms.isOpen_openSquare z l) mw hP.harmonic_right
      hP.isH10, smul_zero]
  simp only [real_inner_self_eq_norm_sq] at h4
  set a := avgEnergy (openSquare z l) ρ Dw with ha
  have ha0 : 0 ≤ a := avgEnergy_nonneg _ _ _
  rw [h5, sub_zero, ← avgEnergy_sq hc, ← ha] at h4
  rw [← avgEnergy_sq hc, ← ha, hpn] at h3
  have h6 : σ * (√σ)⁻¹ ^ 2 = 1 := by field_simp; rw [Real.sq_sqrt hσ.le]
  have h7 : coarseForm (openSquare z l) ρ k p₀ (√σ • e) - 2 = (2 * a) ^ 2 := by
    rw [hpσ]; linear_combination -h3 + 2 * h6
  rw [h7, Real.sqrt_sq (by positivity)]
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact le_max_right _ _
  refine le_max_of_le_left ?_
  have h8 := (real_inner_le_norm p₀ _).trans (mul_le_mul_of_nonneg_left
    (h w Dw hP.isH1_right hP.harmonic_right) (norm_nonneg p₀))
  rw [h4, hpn, ← ha] at h8
  refine le_of_mul_le_mul_right ?_ h0
  calc 2 * a * a = 2 * a ^ 2 := by ring
    _ ≤ (√σ)⁻¹ * (B * a) := h8
    _ = B / √σ * a := by ring

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf Norms Spaces

/-- (3.11), §3.3. -/
theorem TK.FluxGradient.proof : TK.FluxGradient.Stmt := by
  intro z l σ ρ k hl hσ hc v q hv hsol
  have hs := Real.sqrt_pos.2 hσ
  have hss : √σ * √σ = σ := Real.mul_self_sqrt hσ.le
  have hfin := (CG.ExcessFinite.proof z l σ ρ k hl hσ hc).1
  set A := ⨍ x in openSquare z l, (flux ρ k q x - σ • q x) with hA
  set d := (defect (openSquare z l) ρ k σ).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  set E := avgEnergy (openSquare z l) ρ q with hE
  have hE0 : 0 ≤ E := avgEnergy_nonneg _ _ _
  obtain ⟨u, w, φ, Du, Dw, Dφ, hP⟩ := TK.PairExists.proof z l σ ρ (-k) hl hσ hc.neg A
  obtain ⟨h1, -, -, h2⟩ := TK.PairIdentities.proof z l σ ρ (-k) hl hσ hc.neg _ _ _ _ _ _ _ hP
  have h3 := (h1 v q hv).1
  rw [neg_neg] at h3
  have h4 : ⨍ x in openSquare z l, ⟪flux ρ k q x, Dφ x⟫ = 0 := by
    rw [setAverage_eq, weakSol_h10 hc (Norms.isOpen_openSquare z l) hv.gradMemLp hsol hP.isH10,
      smul_zero]
  rw [h4, sub_zero, ← hA, real_inner_self_eq_norm_sq] at h3
  have h5 := average_inner_le hc hv.gradMemLp hP.isH1_right.gradMemLp
  set a := avgEnergy (openSquare z l) ρ Dw with ha
  have ha0 : 0 ≤ a := avgEnergy_nonneg _ _ _
  rw [← avgEnergy_sq hc, ← ha, Coarse.defect_neg, ← ENNReal.ofReal_toReal hfin, ← hd,
    ← ENNReal.ofReal_pow hd0, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h6 : 2 * a ≤ √σ * ‖A‖ * d := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      _ ≤ _ := h2
      _ = (√σ * ‖A‖ * d) ^ 2 := by rw [mul_pow, mul_pow, sq √σ, hss]
  have h7 : ‖A‖ ≤ √σ * d * E := by
    rcases (norm_nonneg A).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    refine le_of_mul_le_mul_right ?_ h0
    calc ‖A‖ * ‖A‖ = ‖A‖ ^ 2 := by ring
      _ ≤ 2 * (E * a) := by rw [h3]; linarith
      _ = E * (2 * a) := by ring
      _ ≤ E * (√σ * ‖A‖ * d) := mul_le_mul_of_nonneg_left h6 hE0
      _ = √σ * d * E * ‖A‖ := by ring
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← hd,
    ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h7

/-- Lemma 6.2 (i), "no smaller constant works for both choices", §6.2. -/
theorem TK.DefectSharp.proof : TK.DefectSharp.Stmt := by
  intro z l σ B ρ k hl hσ hc hB h
  have hB' : max (B / √σ) 0 = B / √σ := max_eq_left (by positivity)
  refine iSup_le fun e => iSup_le fun he => iSup_le fun t => iSup_le fun ht =>
    ENNReal.ofReal_le_ofReal ?_
  rcases ht with rfl | rfl
  · have := form_le_of_flux hl hσ hc (h (-k) (Or.inr rfl)) he
    rw [hB'] at this
    rwa [one_mul]
  · have := form_le_of_flux hl hσ hc.neg (B := B) (by simpa using h k (Or.inl rfl)) he
    rwa [hB', Coarse.coarseForm_neg, ← neg_smul, ← neg_one_mul] at this

end PlanarDrift
