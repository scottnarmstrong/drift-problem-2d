module

public import PlanarDrift.Proofs.Excess.FluxDefect.Form
public import PlanarDrift.Proofs.Excess.FluxDefect.Energy

/-! The flux defect and the pair: targets `Excess.FluxDefectPair`, Lemma 12.1 (i), §12.1
and §12.1, and `Excess.FluxDefectAffine`, Lemma 12.1 (ii), §12.1 and §12.1.

The bilinear form is computed with the minimizer for `(p, σp)` and the constant competitor for
`(q, -σq)`: the form at `(p, σp) + t (q, -σq)` is at most the average of the integrand for the sum
of the two, with equality at `t = 0`, so the two linear terms are equal. -/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
open PlanarDrift.Contraction (average_nonneg average_mul avgEnergy_sq avgEnergy_nonneg flux_sub)

namespace PlanarDrift

namespace FluxDefect

open Spaces

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ} {σ : ℝ} {p : Plane} {u w φ : Plane → ℝ}
  {Du Dw Dφ : Plane → Plane}

/-- The integrand of (3.9) for the minimizer plus `t` times the constant competitor. -/
theorem integrand_line {r : ℝ} (hr : r ≠ 0) (κ σ t : ℝ) (a b q : Plane) :
    r * ‖a + b + t • q‖ ^ 2 +
      r⁻¹ * ‖r • a - κ • rot a - (r • b + κ • rot b) - t • σ • q + κ • rot (a + b + t • q)‖ ^ 2 =
    2 * (r * ‖a‖ ^ 2) + 2 * (r * ‖b‖ ^ 2) +
      (2 * t * (⟪q, r • a - κ • rot a - σ • a⟫ + ⟪q, r • b + κ • rot b + σ • b⟫) +
        t ^ 2 * (r * ‖q‖ ^ 2 + r⁻¹ * ‖κ • rot q - σ • q‖ ^ 2)) := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, rot_apply_zero, rot_apply_one, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-- §12.1: `(p, σp)·𝐀(q, -σq) = q·⨍(𝐚-σ)∇u + q·⨍(𝐚ᵗ+σ)∇w`. -/
theorem pair_bilinear (hP : TK.PairIdentities.Stmt) (hl : 0 < l) (hσ : 0 < σ)
    (hc : IsCoeff (openSquare z l) ρ k)
    {B : Plane × Plane →ₗ[ℝ] Plane × Plane →ₗ[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hB : ∀ p q, coarseForm (openSquare z l) ρ k p q = B (p, q) (p, q))
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) (q : Plane) :
    B (p, σ • p) (q, -(σ • q)) = ⟪q, ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x)⟫ +
      ⟪q, ⨍ x in openSquare z l, (flux ρ (-k) Dw x + σ • Dw x)⟫ := by
  have hv := (hP z l σ ρ k hl hσ hc p u w φ Du Dw Dφ h).2.2.1
  have hen := pair_energy hl hc h
  have hu := h.isH1_left.gradMemLp
  have hw := h.isH1_right.gradMemLp
  have hc' := isCoeff_neg hc
  have hρ := ae_pos hc
  have i1 := integrable_rho_sq hc hu
  have i2 := integrable_rho_sq hc hw
  have ju : Integrable (fun x => flux ρ k Du x - σ • Du x) (volume.restrict (openSquare z l)) :=
    (integrable_sq (memLp_flux hc hu)).sub ((integrable_sq hu).smul σ)
  have jw : Integrable (fun x => flux ρ (-k) Dw x + σ • Dw x)
      (volume.restrict (openSquare z l)) :=
    (integrable_sq (memLp_flux hc' hw)).add ((integrable_sq hw).smul σ)
  have i3 : Integrable (fun x => ⟪q, flux ρ k Du x - σ • Du x⟫)
      (volume.restrict (openSquare z l)) := ju.const_inner q
  have i4 : Integrable (fun x => ⟪q, flux ρ (-k) Dw x + σ • Dw x⟫)
      (volume.restrict (openSquare z l)) := jw.const_inner q
  have i5 : Integrable (fun x => ρ x * ‖q‖ ^ 2 + (ρ x)⁻¹ * ‖k x • rot q - σ • q‖ ^ 2)
      (volume.restrict (openSquare z l)) := by
    refine (integrable_rho_sq hc (memLp_const_sq q)).add ?_
    have hm : MemLp (fun x => k x • rot q - σ • q) 2 (volume.restrict (openSquare z l)) :=
      ((memLp_top_k hc).smul (r := 2) (memLp_const_sq (rot q))).sub (memLp_const_sq (σ • q))
    have := DirichletAux.integrable_inner ((memLp_top_inv hc).smul (r := 2) hm) hm
    simpa only [Pi.smul_apply', real_inner_smul_left, real_inner_self_eq_norm_sq] using this
  have key : ∀ t : ℝ, 0 ≤ ((⨍ x in openSquare z l,
        (ρ x * ‖q‖ ^ 2 + (ρ x)⁻¹ * ‖k x • rot q - σ • q‖ ^ 2)) -
          B (q, -(σ • q)) (q, -(σ • q))) * (t * t) +
      2 * (⟪q, ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x)⟫ +
        ⟪q, ⨍ x in openSquare z l, (flux ρ (-k) Dw x + σ • Dw x)⟫ -
          B (p, σ • p) (q, -(σ • q))) * t + 0 := fun t => by
    have hle : coarseForm (openSquare z l) ρ k (p + t • q) (σ • p + t • -(σ • q)) ≤
        ⨍ x in openSquare z l, (ρ x * ‖(p + t • q) + Dφ x‖ ^ 2 + (ρ x)⁻¹ *
          ‖(σ • p + t • -(σ • q)) + (flux ρ k Du x - flux ρ (-k) Dw x - σ • p) +
            k x • rot ((p + t • q) + Dφ x)‖ ^ 2) := by
      refine csInf_le ⟨0, ?_⟩ ⟨φ, Dφ, _, h.isH10, h.flux, rfl⟩
      rintro m ⟨φ, r, G, -, -, rfl⟩
      exact average_nonneg (hρ.mono fun x hx => by positivity)
    have e : (fun x => ρ x * ‖(p + t • q) + Dφ x‖ ^ 2 + (ρ x)⁻¹ *
          ‖(σ • p + t • -(σ • q)) + (flux ρ k Du x - flux ρ (-k) Dw x - σ • p) +
            k x • rot ((p + t • q) + Dφ x)‖ ^ 2) =ᵐ[volume.restrict (openSquare z l)]
        fun x => 2 * (ρ x * ‖Du x‖ ^ 2) + 2 * (ρ x * ‖Dw x‖ ^ 2) +
          (2 * t * (⟪q, flux ρ k Du x - σ • Du x⟫ + ⟪q, flux ρ (-k) Dw x + σ • Dw x⟫) +
            t ^ 2 * (ρ x * ‖q‖ ^ 2 + (ρ x)⁻¹ * ‖k x • rot q - σ • q‖ ^ 2)) := by
      filter_upwards [hρ, h.sum_grad] with x hx hg
      have e1 : (p + t • q) + Dφ x = Du x + Dw x + t • q := by rw [hg]; abel
      have e2 : ∀ v : Plane, (σ • p + t • -(σ • q)) +
          (flux ρ k Du x - flux ρ (-k) Dw x - σ • p) + v =
          ρ x • Du x - k x • rot (Du x) - (ρ x • Dw x + k x • rot (Dw x)) - t • σ • q + v :=
        fun v => by
          simp only [flux, Pi.neg_apply, neg_smul, smul_neg, sub_neg_eq_add]; abel
      have e3 : flux ρ (-k) Dw x = ρ x • Dw x + k x • rot (Dw x) := by
        simp only [flux, Pi.neg_apply, neg_smul, sub_neg_eq_add]
      rw [e1, e2, integrand_line hx.ne', e3, flux]
    rw [avg_congr e, avg_add ((i1.const_mul 2).fun_add (i2.const_mul 2))
      (((i3.fun_add i4).const_mul (2 * t)).fun_add (i5.const_mul (t ^ 2))),
      avg_add (i1.const_mul 2) (i2.const_mul 2),
      avg_add ((i3.fun_add i4).const_mul (2 * t)) (i5.const_mul (t ^ 2)), average_mul, average_mul,
      average_mul, average_mul, avg_add i3 i4, avg_inner q ju, avg_inner q jw, hen, hB] at hle
    have e4 : (p + t • q, σ • p + t • -(σ • q)) = (p, σ • p) + t • (q, -(σ • q)) := by
      rw [Prod.smul_mk, Prod.mk_add_mk]
    rw [e4] at hle
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hle
    rw [hs (q, -(σ • q)) (p, σ • p), ← hB p (σ • p)] at hle
    linarith
  have hd := discrim_le_zero key
  rw [discrim, mul_zero, sub_zero] at hd
  have h0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _))
  linarith

/-- §12.1: the two averages in `pair_bilinear` are equal. -/
theorem pair_avg_eq (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    ⨍ x in openSquare z l, (flux ρ (-k) Dw x + σ • Dw x) =
      ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x) := by
  have hu := h.isH1_left.gradMemLp
  have hw := h.isH1_right.gradMemLp
  have hc' := isCoeff_neg hc
  have h1 := avg_orth h.flux
  have h2 := pair_avg_sum hl h
  have a := integrable_sq (memLp_flux hc hu)
  have b := integrable_sq (memLp_flux hc' hw)
  rw [avg_sub (int_sub a b) (integrable_sq (memLp_const_sq _)), avg_sub a b, avg_const hl,
    sub_eq_zero] at h1
  rw [(avg_flux hc' σ hw).1, (avg_flux hc σ hu).2, eq_sub_iff_add_eq, add_assoc, ← smul_add,
    add_comm (⨍ x in openSquare z l, Dw x), h2, ← h1]
  abel

/-- (3.11) with a real bound of the defect. -/
theorem flux_le (hF : TK.FluxGradient.Stmt) (hl : 0 < l) (hσ : 0 < σ) {E : ℝ} (hE : 0 ≤ E)
    (hc : IsCoeff (openSquare z l) ρ k)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv) :
    ‖⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)‖ ≤
      √σ * E * avgEnergy (openSquare z l) ρ Dv := by
  have h := (hF z l σ ρ k hl hσ hc v Dv hv hs).trans
    (mul_le_mul_left (mul_le_mul_right hd _) _)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (avgEnergy_nonneg _ _ _))).1 h

/-- §12.1: `Z(w) ≤ ½ σ^{1/2} E |p|`. -/
theorem pair_right_le (hP : TK.PairIdentities.Stmt) (hl : 0 < l) (hσ : 0 < σ) {E : ℝ}
    (hE : 0 ≤ E) (hc : IsCoeff (openSquare z l) ρ k)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    avgEnergy (openSquare z l) ρ Dw ≤ √σ / 2 * E * ‖p‖ := by
  have h1 := ((hP z l σ ρ k hl hσ hc p u w φ Du Dw Dφ h).2.2.2).trans
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hd 2) _)
  rw [← ENNReal.ofReal_pow hE, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← avgEnergy_sq hc] at h1
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  have := Real.sq_sqrt hσ.le
  calc avgEnergy (openSquare z l) ρ Dw ^ 2 ≤ σ * ‖p‖ ^ 2 * E ^ 2 / 4 := by linarith
    _ = √σ ^ 2 * ‖p‖ ^ 2 * E ^ 2 / 4 := by rw [this]
    _ = (√σ / 2 * E * ‖p‖) ^ 2 := by ring

/-- §12.1: `Z(u)² ≤ (2 + E²)|p|²`. -/
theorem pair_left_le (hP : TK.PairIdentities.Stmt) (hl : 0 < l) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    {E : ℝ} (hE : 0 ≤ E) (hc : IsCoeff (openSquare z l) ρ k)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    avgEnergy (openSquare z l) ρ Du ^ 2 ≤ (2 + E ^ 2) * ‖p‖ ^ 2 := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have h1 := pow_le_pow_left₀ (avgEnergy_nonneg _ _ _) (pair_right_le hP hl hσ0 hE hc hd h) 2
  rw [avgEnergy_sq hc] at h1
  rw [avgEnergy_sq hc, pair_energy hl hc h]
  have e : (√σ / 2 * E * ‖p‖) ^ 2 = σ * (E ^ 2 * ‖p‖ ^ 2) / 4 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hσ0.le]; ring
  rw [e] at h1
  have a := mul_le_mul_of_nonneg_right hσ.2 (sq_nonneg ‖p‖)
  have b := mul_le_mul_of_nonneg_right hσ.2 (by positivity : 0 ≤ E ^ 2 * ‖p‖ ^ 2)
  nlinarith [mul_nonneg (sq_nonneg E) (sq_nonneg ‖p‖)]

theorem sqrt_le_two (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) : √σ ≤ 3 / 2 :=
  (Real.sqrt_le_left (by norm_num)).2 (by linarith [hσ.2])

end FluxDefect

open FluxDefect

/-- Lemma 12.1 (i), §12.1, §12.1. -/
theorem Excess.FluxDefectPair.proof_of (hQ : CG.Quadratic.Stmt) (hEx : TK.PairExists.Stmt)
    (hP : TK.PairIdentities.Stmt) (hF : TK.FluxGradient.Stmt) : Excess.FluxDefectPair.Stmt := by
  intro z l hl ρ k σ E hc hσ hE hd
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have main : ∀ (p : Plane) (u w φ : Plane → ℝ) (Du Dw Dφ : Plane → Plane),
      IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ →
      matVec (fluxDefect (openSquare z l) ρ k σ) p =
          ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x) := by
    intro p u w φ Du Dw Dφ h
    obtain ⟨B, hs, hB⟩ := hQ z l ρ k hl hc
    refine ext_inner_left ℝ fun q => ?_
    rw [(inner_fluxDefect hs hB σ p q).1, pair_bilinear hP hl hσ0 hc hs hB h, pair_avg_eq hl hc h]
    ring
  refine ⟨fun p => ?_, fun p u w φ Du Dw Dφ h => ⟨main _ _ _ _ _ _ _ h,
    pair_right_le hP hl hσ0 hE hc hd h, pair_left_le hP hl hσ hE hc hd h⟩⟩
  obtain ⟨u, w, φ, Du, Dw, Dφ, h⟩ := hEx z l σ ρ k hl hσ0 hc p
  rw [main _ _ _ _ _ _ _ h]
  refine (flux_le hF hl hσ0 hE hc hd h.isH1_left h.harmonic_left).trans ?_
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
  have h1 := pair_left_le hP hl hσ hE hc hd h
  calc (√σ * E * avgEnergy (openSquare z l) ρ Du) ^ 2
      = σ * E ^ 2 * avgEnergy (openSquare z l) ρ Du ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hσ0.le]
    _ ≤ 2 * E ^ 2 * ((2 + E ^ 2) * ‖p‖ ^ 2) := by
        gcongr
        exact hσ.2
    _ ≤ (2 * (1 + E) * E * ‖p‖) ^ 2 := by
        have : 0 ≤ E ^ 2 * ‖p‖ ^ 2 * (8 * E + 2 * E ^ 2) := by positivity
        nlinarith

/-- Lemma 12.1 (ii), §12.1, §12.1. -/
theorem Excess.FluxDefectAffine.proof_of (hW : Bg.WeakSolH10.Stmt) (hQ : CG.Quadratic.Stmt)
    (hEx : TK.PairExists.Stmt) (hP : TK.PairIdentities.Stmt) (hF : TK.FluxGradient.Stmt) :
    Excess.FluxDefectAffine.Stmt := by
  intro z l hl ρ k σ E hc hσ hE hd p ψ Dψ hψ hs h0
  have hσ0 : 0 < σ := by linarith [hσ.1]
  obtain ⟨u, w, φ, Du, Dw, Dφ, h⟩ := hEx z l σ ρ k hl hσ0 hc p
  have hu := h.isH1_left
  rw [((Excess.FluxDefectPair.proof_of hQ hEx hP hF z l hl ρ k σ E hc hσ hE hd).2
    p u w φ Du Dw Dφ h).1]
  have hv : IsH1 (openSquare z l) (fun x => ψ x - u x) fun x => Dψ x - Du x := hψ.sub hu
  have hvs := isWeakSol_sub hc hψ.gradMemLp hu.gradMemLp hs h.harmonic_left
  have hb : IsH10 (openSquare z l) (fun x => (ψ x - u x) - w x)
      fun x => (Dψ x - Du x) - Dw x := by
    refine (h0.sub h.isH10).congr_ae ?_ ?_
    · filter_upwards [h.sum_eq] with x hx
      simp only [Pi.sub_apply]
      linarith
    · filter_upwards [h.sum_grad] with x hx
      simp only [Pi.sub_apply]
      rw [sub_sub (Dψ x) (Du x), hx, sub_sub]
  have hZ := Excess.SameEnergy.proof_of hW z l hl ρ k hc _ w _ Dw hv hvs h.isH1_right
    h.harmonic_right hb
  have h1 := flux_le hF hl hσ0 hE hc hd hv hvs
  rw [hZ] at h1
  have e : (⨍ x in openSquare z l, (flux ρ k Dψ x - σ • Dψ x)) -
      ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x) =
      ⨍ x in openSquare z l, (flux ρ k (fun y => Dψ y - Du y) x - σ • (Dψ x - Du x)) := by
    rw [(avg_flux hc σ hv.gradMemLp).2, (avg_flux hc σ hψ.gradMemLp).2,
      (avg_flux hc σ hu.gradMemLp).2, avg_sub (integrable_sq hψ.gradMemLp)
      (integrable_sq hu.gradMemLp), smul_sub]
    simp only [flux_sub]
    rw [avg_sub (integrable_sq (memLp_flux hc hψ.gradMemLp))
      (integrable_sq (memLp_flux hc hu.gradMemLp))]
    abel
  rw [e]
  calc _ ≤ √σ * E * (√σ / 2 * E * ‖p‖) :=
        h1.trans (mul_le_mul_of_nonneg_left (pair_right_le hP hl hσ0 hE hc hd h) (by positivity))
    _ = σ / 2 * (E ^ 2 * ‖p‖) := by
        rw [← Real.mul_self_sqrt hσ0.le]; simp only [Real.sqrt_mul_self (Real.sqrt_nonneg σ)]; ring
    _ ≤ 1 * (E ^ 2 * ‖p‖) := by gcongr; linarith [hσ.2]
    _ = E ^ 2 * ‖p‖ := one_mul _

end PlanarDrift
