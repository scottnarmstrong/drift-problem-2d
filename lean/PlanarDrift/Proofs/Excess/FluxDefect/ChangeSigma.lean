module

public import PlanarDrift.Proofs.Excess.FluxDefect.Pair

/-! The change of `σ`: target `Excess.ChangeSigma`, Lemma 12.1 (iii), §12.1 and
§12.1. The constant is `257`. -/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
open PlanarDrift.Contraction (avgEnergy_nonneg)

namespace PlanarDrift

namespace FluxDefect

open Spaces

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ} {σ E : ℝ}

/-- §12.1: the average of the gradient of a solution is bounded by its energy. -/
theorem avg_grad_le (hW : Bg.WeakSolH10.Stmt) (hEx : TK.PairExists.Stmt)
    (hP : TK.PairIdentities.Stmt) (hF : TK.FluxGradient.Stmt) (hl : 0 < l)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : 0 ≤ E) (hc : IsCoeff (openSquare z l) ρ k)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) :
    ‖⨍ x in openSquare z l, Dv x‖ ≤ (3 + 4 * E) * avgEnergy (openSquare z l) ρ Dv := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set m := ⨍ x in openSquare z l, Dv x with hm
  set Z := avgEnergy (openSquare z l) ρ Dv with hZ
  have hZ0 : 0 ≤ Z := avgEnergy_nonneg _ _ _
  obtain ⟨u, w, φ, Du, Dw, Dφ, h⟩ := hEx z l σ ρ k hl hσ0 hc m
  have h1 := pair_gradient hc h hv
  rw [avg_flux_H10 hW hc hv.gradMemLp hs h.isH10, sub_zero] at h1
  have h2 := avg_rho_inner_le hc hv.gradMemLp h.isH1_left.gradMemLp
  have h3 := flux_le hF hl hσ0 hE hc hd hv hs
  have h4 : avgEnergy (openSquare z l) ρ Du ≤ (3 / 2 + E) * ‖m‖ := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    refine (pair_left_le hP hl hσ hE hc hd h).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h5 : 2 * σ * ‖m‖ ^ 2 = 2 * (⨍ x in openSquare z l, ρ x * ⟪Dv x, Du x⟫) -
      ⟪m, ⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)⟫ := by
    rw [← h1, (avg_flux hc σ hv.gradMemLp).1, (avg_flux hc σ hv.gradMemLp).2, ← hm,
      inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h6 : -⟪m, ⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)⟫ ≤
      ‖m‖ * (3 / 2 * E * Z) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _)
    have := sqrt_le_two hσ
    gcongr
  have h7 := mul_le_mul_of_nonneg_left h4 hZ0
  rcases (norm_nonneg m).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  refine le_of_mul_le_mul_left ?_ h0
  have h8 := mul_le_mul_of_nonneg_right hσ.1 (sq_nonneg ‖m‖)
  have h9 : 0 ≤ ‖m‖ * (E * Z) := by positivity
  nlinarith

/-- §12.1: the first claim for one of the two fields, before the least constant is used. -/
theorem flux_change_le (hW : Bg.WeakSolH10.Stmt) (hEx : TK.PairExists.Stmt)
    (hP : TK.PairIdentities.Stmt) (hF : TK.FluxGradient.Stmt) (hl : 0 < l) {σ' : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hσ' : σ' ∈ Icc (1 / 2 : ℝ) 2) (hE : 0 ≤ E)
    (hc : IsCoeff (openSquare z l) ρ k)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) :
    ‖⨍ x in openSquare z l, (flux ρ k Dv x - σ' • Dv x)‖ ≤
      8 * (E + |σ - σ'|) * avgEnergy (openSquare z l) ρ Dv := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have h1 := avg_grad_le hW hEx hP hF hl hσ hE hc hd hv hs
  have h2 := flux_le hF hl hσ0 hE hc hd hv hs
  have hZ0 := avgEnergy_nonneg (openSquare z l) ρ Dv
  have e : ⨍ x in openSquare z l, (flux ρ k Dv x - σ' • Dv x) =
      (⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)) +
        (σ - σ') • ⨍ x in openSquare z l, Dv x := by
    rw [(avg_flux hc σ hv.gradMemLp).2, (avg_flux hc σ' hv.gradMemLp).2, sub_smul]
    abel
  have ha : |σ - σ'| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hσ.1, hσ'.2], by linarith [hσ.2, hσ'.1]⟩
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (σ - σ'))
  have h4 : √σ * E * avgEnergy (openSquare z l) ρ Dv ≤
      3 / 2 * E * avgEnergy (openSquare z l) ρ Dv := by
    have := sqrt_le_two hσ
    gcongr
  have h5 := mul_le_mul_of_nonneg_right ha (mul_nonneg hE hZ0)
  have h6 := mul_nonneg (abs_nonneg (σ - σ')) hZ0
  have h7 := mul_nonneg hE hZ0
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith

end FluxDefect

open FluxDefect Spaces

/-- Lemma 12.1 (iii), §12.1, §12.1. -/
theorem Excess.ChangeSigma.proof_of (hW : Bg.WeakSolH10.Stmt) (hDir : Bg.Dirichlet.Stmt)
    (hQ : CG.Quadratic.Stmt) (hEx : TK.PairExists.Stmt) (hP : TK.PairIdentities.Stmt)
    (hF : TK.FluxGradient.Stmt) (hS : TK.DefectSharp.Stmt) : Excess.ChangeSigma.Stmt := by
  refine ⟨257, by norm_num, fun z l hl ρ k σ σ' E hc hσ hσ' hE hd => ?_⟩
  have hσ0 : 0 < σ' := by linarith [hσ'.1]
  have hX : 0 ≤ E + |σ - σ'| := by positivity
  have h1 : defect (openSquare z l) ρ k σ' ≤ ENNReal.ofReal (16 * (E + |σ - σ'|)) := by
    refine (hS z l σ' (8 * (E + |σ - σ'|)) ρ k hl hσ0 hc (by positivity) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rintro k' (rfl | rfl) v p hv hs
      · exact flux_change_le hW hEx hP hF hl hσ hσ' hE hc hd hv hs
      · exact flux_change_le hW hEx hP hF hl hσ hσ' hE (isCoeff_neg hc)
          (by rwa [Coarse.defect_neg]) hv hs
    · have h2 : (1 / 2 : ℝ) ≤ √σ' := Real.le_sqrt_of_sq_le (by linarith [hσ'.1])
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (by linarith)), fun p => ?_⟩
  obtain ⟨ψ, Dψ, hψ, h0, hs, -⟩ := hDir (openSquare z l) ρ k 0 (isOpen_openSquare z l)
    (isBounded_openSquare z l) hc le_rfl _ _ (isH1_affine z l p) 0 0 MemLp.zero MemLp.zero
  have hs' : IsWeakSol (openSquare z l) ρ k 0 0 Dψ := by
    intro φ hφ
    simpa using hs φ hφ
  have hA := Excess.FluxDefectAffine.proof_of hW hQ hEx hP hF z l hl ρ k
  have a := hA σ E hc hσ hE hd p ψ Dψ hψ hs' h0
  have b := hA σ' _ hc hσ' (by positivity) h1 p ψ Dψ hψ hs' h0
  have hm : ⨍ x in openSquare z l, Dψ x = p := by
    have := avg_grad_H10 h0
    rwa [avg_sub (integrable_sq hψ.gradMemLp) (integrable_sq (memLp_const_sq p)), avg_const hl,
      sub_eq_zero] at this
  rw [(avg_flux hc _ hψ.gradMemLp).2, hm] at a b
  rw [matVec_sub, matVec_sub, matVec_smul, matVec_one]
  set m := ⨍ x in openSquare z l, flux ρ k Dψ x
  have e : matVec (fluxDefect (openSquare z l) ρ k σ') p -
      matVec (fluxDefect (openSquare z l) ρ k σ) p - (σ - σ') • p =
      (m - σ • p - matVec (fluxDefect (openSquare z l) ρ k σ) p) -
        (m - σ' • p - matVec (fluxDefect (openSquare z l) ρ k σ') p) := by
    rw [sub_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add a b).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg p)
  have : E ^ 2 ≤ (E + |σ - σ'|) ^ 2 :=
    pow_le_pow_left₀ hE (le_add_of_nonneg_right (abs_nonneg _)) 2
  nlinarith

end PlanarDrift
