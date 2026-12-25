module

public import PlanarDrift.Proofs.Elliptic.Coarse.Pairs

/-! Target `TK.PairIdentities` (Lemma 6.1, §6.2, and (6.11), §6.2) of
`Statements/Elliptic/Coarse.lean`. For a pair the fields `F = ∇u + ∇w` and `G = 𝐚∇u - 𝐚ᵗ∇w` are the
minimizer of (3.9) for the data `(p, σp)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l σ : ℝ} {X : Pair}

/-- The second field of an admissible pair against a gradient. -/
lemma integral_snd_grad {v : Plane × Plane} (h : Dir (openSquare z l) (X - cst v))
    {f : Plane → ℝ} {q : Plane → Plane} (hf : IsH1 (openSquare z l) f q) :
    ∫ x in openSquare z l, ⟪X.2 x, q x⟫ = ⟪v.2, ∫ x in openSquare z l, q x⟫ := by
  have hG := h.2
  have e : ∀ x, X.2 x = v.2 + (X - cst v).2 x := fun x => by simp [cst]
  have i1 := DirichletAux.integrable_inner
    (memLp_const v.2 : MemLp (fun _ : Plane => v.2) 2 (volume.restrict (openSquare z l)))
    hf.gradMemLp
  have i2 := DirichletAux.integrable_inner hG.1 hf.gradMemLp
  rw [integral_congr_ae (g := fun x => ⟪v.2, q x⟫ + ⟪(X - cst v).2 x, q x⟫)
    (.of_forall fun x => by simp only [e x, inner_add_left]), integral_add i1 i2, hG.2 _ _ hf,
    integral_inner (hf.gradMemLp.integrable one_le_two), add_zero]

/-- A solution of the homogeneous equation, tested in `H¹₀`. -/
lemma weakSol_h10 (hc : IsCoeff V ρ k) (hV : IsOpen V) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict V)) (h : IsWeakSol V ρ k 0 0 p) {φ : Plane → ℝ}
    {r : Plane → Plane} (hφ : IsH10 V φ r) : ∫ x in V, ⟪flux ρ k p x, r x⟫ = 0 := by
  rw [Bg.WeakSolH10.proof V ρ k 0 p 0 hV hc MemLp.zero MemLp.zero hp h φ r hφ]
  simp

/-- The minimizer that belongs to a pair of solutions, (6.10). -/
noncomputable def pairMin (ρ k : Plane → ℝ) (Du Dw : Plane → Plane) : Pair :=
  (fun x => Du x + Dw x, fun x => flux ρ k Du x - flux ρ (-k) Dw x)

lemma pairMin_snd (Du Dw : Plane → Plane) (x : Plane) : (pairMin ρ k Du Dw).2 x =
    flux ρ k (pairMin ρ k Du Dw).1 x - (2 * ρ x) • Dw x := by
  simp only [pairMin, flux, Pi.neg_apply, Spaces.rot_add, smul_add, neg_smul, two_mul, add_smul]
  abel

variable {p : Plane} {u w φ : Plane → ℝ} {Du Dw Dφ : Plane → Plane}

theorem isMin_pair (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    IsMin (openSquare z l) ρ k (p, σ • p) (pairMin ρ k Du Dw) := by
  have hd : Dir (openSquare z l) (pairMin ρ k Du Dw - cst (p, σ • p)) := by
    refine ⟨⟨φ, h.isH10.congr_ae (.refl _ _) (h.sum_grad.mono fun x hx => ?_)⟩, h.flux⟩
    simp only [Prod.fst_sub, Pi.sub_apply, pairMin, cst, hx, add_sub_cancel_left]
  have hm : Mem (openSquare z l) (pairMin ρ k Du Dw) :=
    ⟨h.isH1_left.gradMemLp.add h.isH1_right.gradMemLp,
      (hc.memLp_flux h.isH1_left.gradMemLp).sub (hc.neg.memLp_flux h.isH1_right.gradMemLp)⟩
  refine ⟨hd, ?_⟩
  rintro ⟨t, H⟩ ⟨⟨φ', ht⟩, hH⟩
  replace ht : IsH10 (openSquare z l) φ' t := ht
  replace hH : IsOrthGradients (openSquare z l) H := hH
  have mw := h.isH1_right.gradMemLp
  have i1 := DirichletAux.integrable_inner hm.2 ht.gradMemLp
  have i2 := (DirichletAux.integrable_inner (hc.neg.memLp_flux mw) ht.gradMemLp).const_mul 2
  have i3 := DirichletAux.integrable_inner hm.1 hH.1
  have i4 := (DirichletAux.integrable_inner mw hH.1).const_mul 2
  have j1 : ∫ x in openSquare z l, ⟪(pairMin ρ k Du Dw).2 x, t x⟫ = 0 := by
    rw [integral_snd_grad hd ht.toIsH1, Bg.H10MeanGrad.proof _ (Norms.isOpen_openSquare z l)
      (Spaces.isBounded_openSquare z l) _ _ ht, inner_zero_right]
  have j2 := weakSol_h10 hc.neg (Norms.isOpen_openSquare z l) mw h.harmonic_right ht
  have j3 : ∫ x in openSquare z l, ⟪(pairMin ρ k Du Dw).1 x, H x⟫ = 0 := by
    simp only [real_inner_comm (H _)]
    exact hH.2 _ _ (h.isH1_left.add h.isH1_right)
  have j4 : ∫ x in openSquare z l, ⟪Dw x, H x⟫ = 0 := by
    simp only [real_inner_comm (H _)]
    exact hH.2 _ _ h.isH1_right
  have i12 : Integrable (fun x => ⟪(pairMin ρ k Du Dw).2 x, t x⟫ + 2 * ⟪flux ρ (-k) Dw x, t x⟫)
    (volume.restrict (openSquare z l)) := i1.add i2
  have i34 : Integrable (fun x => ⟪(pairMin ρ k Du Dw).1 x, H x⟫ - 2 * ⟪Dw x, H x⟫)
    (volume.restrict (openSquare z l)) := i3.sub i4
  rw [bil, integral_congr_ae ((ae_pos hc).mono fun x hx =>
    den_pair hx.ne' (pairMin ρ k Du Dw).1 Dw (t, H) _ rfl (pairMin_snd Du Dw x)),
    integral_add i12 i34, integral_add i1 i2, integral_sub i3 i4, integral_const_mul,
    integral_const_mul, j1, j2, j3, j4]
  simp

/-- The passage from the pointwise identities of §6.2 to the averages. -/
lemma average_ident {ε : ℝ} {A q G : Plane → Plane} (f : Plane → ℝ)
    (hA : MemLp A 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hφ : MemLp Dφ 2 (volume.restrict (openSquare z l)))
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hi : ∫ x in openSquare z l, ⟪G x, q x⟫ = σ * ⟪p, ∫ x in openSquare z l, q x⟫)
    (h : ∀ᵐ x ∂volume.restrict (openSquare z l),
      ⟪p + Dφ x, A x⟫ - ε * ⟪G x, q x⟫ = 2 * f x) :
    ⟪p, ⨍ x in openSquare z l, (A x - (ε * σ) • q x)⟫ =
      2 * (⨍ x in openSquare z l, f x) - ⨍ x in openSquare z l, ⟪A x, Dφ x⟫ := by
  have mp : MemLp (fun _ : Plane => p) 2 (volume.restrict (openSquare z l)) := memLp_const _
  have i1 := DirichletAux.integrable_inner mp hA
  have i2 := DirichletAux.integrable_inner hA hφ
  have i3 := (DirichletAux.integrable_inner hG hq).const_mul ε
  have e : 2 * (∫ x in openSquare z l, f x) = ⟪p, ∫ x in openSquare z l, A x⟫ +
      (∫ x in openSquare z l, ⟪A x, Dφ x⟫) - ε * (σ * ⟪p, ∫ x in openSquare z l, q x⟫) := by
    have i12 : Integrable (fun x => ⟪p, A x⟫ + ⟪A x, Dφ x⟫) (volume.restrict (openSquare z l)) :=
      i1.add i2
    rw [← integral_const_mul, ← hi, ← integral_inner (hA.integrable one_le_two),
      ← integral_add i1 i2, ← integral_const_mul, ← integral_sub i12 i3]
    refine integral_congr_ae (h.mono fun x hx => ?_)
    simp only [← hx]
    rw [inner_add_left, real_inner_comm (Dφ x) (A x)]
  have i4 : Integrable (fun x => (ε * σ) • q x) (volume.restrict (openSquare z l)) :=
    (hq.integrable one_le_two).fun_smul _
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub (hA.integrable one_le_two) i4,
    integral_smul, inner_smul_right, inner_sub_right,
    inner_smul_right, smul_eq_mul, smul_eq_mul]
  linear_combination (-(volume.real (openSquare z l))⁻¹) * e

lemma IsMin.coarseForm_smul (hc : IsCoeff (openSquare z l) ρ k) (hl : 0 < l) (c : ℝ)
    (p q : Plane) : coarseForm (openSquare z l) ρ k (c • p) (c • q) =
      c ^ 2 * coarseForm (openSquare z l) ρ k p q := by
  obtain ⟨X, hX⟩ := exists_isMin hl hc (p, q)
  rw [hX.coarseForm_eq hc, IsMin.coarseForm_eq (X := c • X) hc (hX.smul c), bil_smul, bil_symm,
    bil_smul]
  ring

/-- The bound (6.11) of the form by the defect, by homogeneity. -/
theorem form_le_defect (hl : 0 < l) (hσ : 0 < σ) (hc : IsCoeff (openSquare z l) ρ k) (p : Plane) :
    ENNReal.ofReal (coarseForm (openSquare z l) ρ k p (σ • p) - 2 * σ * ‖p‖ ^ 2) ≤
      ENNReal.ofReal (σ * ‖p‖ ^ 2) * defect (openSquare z l) ρ k σ ^ 2 := by
  have hs := Real.sqrt_pos.2 hσ
  have hss : √σ * √σ = σ := Real.mul_self_sqrt hσ.le
  rcases eq_or_ne p 0 with rfl | hp
  · have := IsMin.coarseForm_smul hc hl 0 0 0
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at this
    rw [smul_zero, this, norm_zero]
    simp
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  set e : Plane := ‖p‖⁻¹ • p with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
  set a := coarseForm (openSquare z l) ρ k ((√σ)⁻¹ • e) ((1 * √σ) • e) - 2 with ha
  have h1 : coarseForm (openSquare z l) ρ k p (σ • p) - 2 * σ * ‖p‖ ^ 2 = σ * ‖p‖ ^ 2 * a := by
    have h := IsMin.coarseForm_smul hc hl (√σ * ‖p‖) ((√σ)⁻¹ • e) ((1 * √σ) • e)
    have e1 : (√σ * ‖p‖) • (√σ)⁻¹ • e = p := by
      rw [he, smul_smul, smul_smul,
        show √σ * ‖p‖ * (√σ)⁻¹ * ‖p‖⁻¹ = 1 by field_simp, one_smul]
    have e2 : (√σ * ‖p‖) • (1 * √σ) • e = σ • p := by
      rw [he, smul_smul, smul_smul]
      congr 1
      field_simp
      rw [sq, hss]
    rw [e1, e2, mul_pow, sq √σ, hss] at h
    rw [h, ha]
    ring
  rw [h1, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have h2 : ENNReal.ofReal a ≤ ENNReal.ofReal √a ^ 2 := by
    rcases le_total a 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  refine h2.trans (pow_le_pow_left' ?_ 2)
  exact le_iSup_of_le e (le_iSup_of_le he1 (le_iSup_of_le 1 (le_iSup_of_le (Or.inl rfl) le_rfl)))

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf Norms Spaces

/-- Lemma 6.1, the identities, and (6.11). -/
theorem TK.PairIdentities.proof : TK.PairIdentities.Stmt := by
  intro z l σ ρ k hl hσ hc p u w φ Du Dw Dφ h
  have hmin := isMin_pair hc h
  have hm := hmin.mem
  have mu := h.isH1_left.gradMemLp
  have mw := h.isH1_right.gradMemLp
  have hform : 4 * ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2 =
      coarseForm (openSquare z l) ρ k p (σ • p) - 2 * σ * ‖p‖ ^ 2 := by
    have h1 := (average_flux hl hc hmin.dir).1
    rw [← hmin.coarseForm_eq hc, inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc] at h1
    rw [← h1, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae ((ae_pos hc).mono fun x hx => ?_)
    simp only [pairMin_snd Du Dw x, sub_sub_cancel_left, norm_neg, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  refine ⟨fun v q hv => ⟨?_, ?_⟩, ?_, hform, ?_⟩
  · have hi := integral_snd_grad hmin.dir hv
    rw [real_inner_smul_left] at hi
    have := average_ident (ε := 1) (fun x => ρ x * ⟪q x, Dw x⟫)
      (hc.neg.memLp_flux hv.gradMemLp) hv.gradMemLp
      h.isH10.gradMemLp hm.2 hi (h.sum_grad.mono fun x hx => ?_)
    · simpa only [one_mul] using this
    · rw [← hx]
      simp only [pairMin, flux, Pi.neg_apply, inner_sub_left, inner_sub_right, inner_add_left,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (rot (q x)) (Du x), real_inner_comm (rot (q x)) (Dw x),
        inner_rot_comm (q x), inner_rot_comm (q x), real_inner_comm (q x) (Dw x)]
      ring
  · have hi := integral_snd_grad hmin.dir hv
    rw [real_inner_smul_left] at hi
    have := average_ident (ε := -1) (fun x => ρ x * ⟪q x, Du x⟫)
      (hc.memLp_flux hv.gradMemLp) hv.gradMemLp
      h.isH10.gradMemLp hm.2 hi (h.sum_grad.mono fun x hx => ?_)
    · simpa only [neg_mul, one_mul, neg_smul, sub_neg_eq_add] using this
    · rw [← hx]
      simp only [pairMin, flux, Pi.neg_apply, inner_sub_left, inner_sub_right, inner_add_left,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (rot (q x)) (Du x), real_inner_comm (rot (q x)) (Dw x),
        inner_rot_comm (q x), inner_rot_comm (q x), real_inner_comm (q x) (Du x)]
      ring
  · have h1 := integral_inner_pair hmin.dir
    have i1 : Integrable (fun x => ρ x * ‖Du x‖ ^ 2) (volume.restrict (openSquare z l)) :=
      (DirichletAux.integrable_inner (hc.memLp_flux mu) mu).congr
        (.of_forall fun x => DirichletAux.inner_flux_self Du x)
    have i2 : Integrable (fun x => ρ x * ‖Dw x‖ ^ 2) (volume.restrict (openSquare z l)) :=
      (DirichletAux.integrable_inner (hc.memLp_flux mw) mw).congr
        (.of_forall fun x => DirichletAux.inner_flux_self Dw x)
    have hv := (vol_pos z hl).ne'
    have e : ∫ x in openSquare z l, ⟪(pairMin ρ k Du Dw).1 x, (pairMin ρ k Du Dw).2 x⟫ =
        (∫ x in openSquare z l, ρ x * ‖Du x‖ ^ 2) - ∫ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2 := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [pairMin, flux, Pi.neg_apply, inner_sub_right, inner_add_left,
        real_inner_smul_right, real_inner_comm (rot _), inner_rot_self,
        real_inner_self_eq_norm_sq]
      rw [inner_rot_comm (Du x) (Dw x), real_inner_comm (Du x) (Dw x)]
      ring
    rw [e, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, eq_add_of_sub_eq h1]
    field_simp
  · rw [hform]
    exact form_le_defect hl hσ hc p

end PlanarDrift
