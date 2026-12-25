module

public import PlanarDrift.Proofs.Flow.Square.Frame
import PlanarDrift.Proofs.Residual.Tests.HaloNorm
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Lemma 7.2, §7.1: the contributions of one cell to the right side of the energy
estimate, and the inequality between the integrals of `w²` over three concentric squares. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

/-- The bounds of a cutoff function which the cells use. -/
structure IsCutoff (B : ℝ) (θ : Plane → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ θ x
  le_one : ∀ x, θ x ≤ 1
  cont : Continuous (∇ θ)
  cont' : Continuous θ
  grad : ∀ x, ‖∇ θ x‖ ≤ B
  lip : ∀ x y, |θ x - θ y| ≤ B * ‖x - y‖
  lipGrad : ∀ x y, ‖∇ θ x - ∇ θ y‖ ≤ B * ‖x - y‖

/-- The three terms of the energy estimate in one cell. -/
theorem exists_cell_bound (hI : TK.Interior.Stmt) {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 < C ∧
    ∀ (δ ℓ σ c₁ : ℝ) (z : Plane) (ρ k w : Plane → ℝ) (e p : Plane → Plane), 0 ≤ δ → δ ≤ 1 / 13 →
    IsFrameSol δ z ℓ ρ k e σ c₁ w p → ∀ (θ : Plane → ℝ), IsCutoff B θ → ∀ y : Plane,
    openSquare y 3 ⊆ openSquare z ℓ →
    |∫ x in openSquare y 1, w x * ⟪∇ θ x, flux ρ k p x⟫| ≤ C * ∫ x in openSquare y 3, w x ^ 2 ∧
    |∫ x in openSquare y 1, w x * ⟪θ x • e x, p x⟫| ≤ C * δ * ∫ x in openSquare y 3, w x ^ 2 ∧
    |∫ x in openSquare y 1, w x ^ 2 * ⟪e x, ∇ θ x⟫| ≤
      C * δ * ∫ x in openSquare y 3, w x ^ 2 := by
  obtain ⟨Ci, hCi, hint⟩ := exists_interior_bound hI
  obtain ⟨Cp, hCp, hpair⟩ := exists_pairing
  have hB0 : 0 < B := by linarith
  refine ⟨7 * B * Cp * Ci ^ 2 + B, by positivity,
    fun δ ℓ σ c₁ z ρ k w e p hδ hδ1 hF θ hθ y hsub => ?_⟩
  set J := ∫ x in openSquare y 3, w x ^ 2 with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg (Norms.isOpen_openSquare _ _).measurableSet
    fun x _ => sq_nonneg _
  have hsub1 : openSquare y 1 ⊆ openSquare z ℓ := (Hoelder.openSquare_mono y (by norm_num)).trans
      hsub
  have hint3 : IntegrableOn (fun x => w x ^ 2) (openSquare y 3) :=
    (hF.isH1.mono (Norms.isOpen_openSquare y 3) hsub).memLp.integrable_sq
  have hm1 := (Norms.isOpen_openSquare y 1).measurableSet
  -- the interior estimate in the cell
  have hw1 := hF.isH1.mono (Norms.isOpen_openSquare y 1) hsub1
  obtain ⟨h1, h2⟩ := hint δ ℓ σ c₁ z ρ k w e p hδ hδ1 hF y (1 / 2) (by norm_num) (by norm_num)
    ((Hoelder.openSquare_mono y (by norm_num)).trans hsub)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h1 h2
  set S := √(∫ x in openSquare y (3 * (1 / 2)), w x ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSJ : S ^ 2 ≤ J := by
    rw [hS, Real.sq_sqrt (setIntegral_nonneg (Norms.isOpen_openSquare _ _).measurableSet
      fun x _ => sq_nonneg _)]
    exact setIntegral_mono_set hint3 (.of_forall fun x => sq_nonneg _)
      (Hoelder.openSquare_mono y (by norm_num)).eventuallyLE
  have hf : (funNorm (1 / 10) y 1 w p).toReal ≤ Ci * S :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (le_add_self.trans h1)
  have hn : (negNorm (1 / 10) y 1 (flux ρ k p)).toReal ≤ Ci * S :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have hp : (negNorm (1 / 10) y 1 p).toReal ≤ Ci * S :=
    le_trans (by simpa using mul_negNorm_toReal_le one_pos hw1) hf
  have hprod : ∀ K N : ℝ, 0 ≤ K → 0 ≤ N → N ≤ Ci * S →
      Cp * 1 ^ 2 * K * N * (funNorm (1 / 10) y 1 w p).toReal ≤ K * (Cp * Ci ^ 2) * J := by
    intro K N hK hN hNS
    have h0 : 0 ≤ Cp * 1 ^ 2 * K := mul_nonneg (mul_nonneg hCp.le (sq_nonneg _)) hK
    calc _ ≤ Cp * 1 ^ 2 * K * (Ci * S) * (Ci * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNS h0) hf ENNReal.toReal_nonneg
            (mul_nonneg h0 (mul_nonneg hCi.le hS0))
      _ = K * (Cp * Ci ^ 2) * S ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSJ
          (mul_nonneg hK (mul_nonneg hCp.le (sq_nonneg _)))
  have hfin : ∀ K : ℝ, K ≤ 7 * B * δ → K * (Cp * Ci ^ 2) * J ≤
      (7 * B * Cp * Ci ^ 2 + B) * δ * J := by
    intro K hK
    have h3 : K * (Cp * Ci ^ 2) ≤ 7 * B * δ * (Cp * Ci ^ 2) :=
      mul_le_mul_of_nonneg_right hK (mul_nonneg hCp.le (sq_nonneg _))
    have h4 : 0 ≤ B * δ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [h3, h4]) hJ0
  refine ⟨?_, ?_, ?_⟩
  · have hh : holderNorm (1 / 8) y 1 (∇ θ) ≤ ENNReal.ofReal (3 * B) := by
      refine (ResidualTests.holderNorm_le_of_bounds (by norm_num) one_pos
          (by positivity : 0 ≤ 2 * B)
        (fun x _ => hθ.grad x) fun x hx x' hx' => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · calc _ ≤ B * ‖x - x'‖ := hθ.lipGrad x x'
          _ ≤ B * (2 * ‖x - x'‖ ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left (lip_le_holder hx hx') hB0.le
          _ = _ := by ring
      · rw [Real.one_rpow]; linarith only [hB0]
    refine (hpair y 1 (3 * B) one_pos (by positivity) _ hh w p _ hw1
      ((hF.coeff.mono hsub1).memLp_flux hw1.gradMemLp)).trans
        ((hprod _ _ (by positivity) ENNReal.toReal_nonneg hn).trans ?_)
    have h3 : 0 ≤ B * (Cp * Ci ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [h3, hB0]) hJ0
  · have hh : holderNorm (1 / 8) y 1 (fun x => θ x • e x) ≤ ENNReal.ofReal (7 * B * δ) := by
      refine (ResidualTests.holderNorm_le_of_bounds (A := δ) (by norm_num) one_pos
        (by positivity : 0 ≤ 2 * B * δ + 4 * δ) (fun x hx => ?_) fun x hx x' hx' => ?_).trans
          (ENNReal.ofReal_le_ofReal ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ.nonneg x)]
        calc _ ≤ 1 * δ :=
              mul_le_mul (hθ.le_one x) (hF.sup x (hsub1 hx)) (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      · have h3 : θ x • e x - θ x' • e x' = (θ x - θ x') • e x + θ x' • (e x - e x') := by
          simp only [sub_smul, smul_sub]; abel
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hθ.nonneg x')]
        have h4 : |θ x - θ x'| ≤ B * (2 * ‖x - x'‖ ^ (1 / 8 : ℝ)) :=
          (hθ.lip x x').trans (mul_le_mul_of_nonneg_left (lip_le_holder hx hx') hB0.le)
        calc _ ≤ B * (2 * ‖x - x'‖ ^ (1 / 8 : ℝ)) * δ +
              1 * (4 * δ * ‖x - x'‖ ^ (1 / 8 : ℝ)) :=
              add_le_add (mul_le_mul h4 (hF.sup x (hsub1 hx)) (norm_nonneg _)
                  ((abs_nonneg _).trans h4))
                (mul_le_mul (hθ.le_one x') (hF.osc x (hsub1 hx) x' (hsub1 hx')) (norm_nonneg _)
                  zero_le_one)
          _ = _ := by ring
      · have := le_mul_of_one_le_left hδ hB
        rw [Real.one_rpow]; linarith only [this]
    exact (hpair y 1 (7 * B * δ) one_pos (by positivity) _ hh w p _ hw1 hw1.gradMemLp).trans
      ((hprod _ _ (by positivity) ENNReal.toReal_nonneg hp).trans (hfin _ le_rfl))
  · have hi1 := hint3.mono_set (Hoelder.openSquare_mono y (by norm_num : (1 : ℝ) ≤ 3))
    calc _ ≤ ∫ x in openSquare y 1, B * δ * w x ^ 2 := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hi1.const_mul _)
            ((ae_restrict_iff' hm1).2 (.of_forall fun x hx => ?_))
          rw [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc _ ≤ ‖e x‖ * ‖∇ θ x‖ := norm_inner_le_norm _ _
            _ ≤ δ * B := mul_le_mul (hF.sup x (hsub1 hx)) (hθ.grad x) (norm_nonneg _) hδ
            _ = _ := mul_comm _ _
      _ = B * δ * ∫ x in openSquare y 1, w x ^ 2 := integral_const_mul _ _
      _ ≤ B * δ * J := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint3 (.of_forall fun x => sq_nonneg _)
            (Hoelder.openSquare_mono y (by norm_num)).eventuallyLE) (mul_nonneg hB0.le hδ)
      _ ≤ _ := by
          have : 0 ≤ 7 * B * Cp * Ci ^ 2 * δ := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith only [this]) hJ0

/-- §7.1: the energy estimate for a solution, with a cutoff function `θ`. -/
theorem energy_ineq {δ ℓ σ c₁ B N : ℝ} {z : Plane} {ρ k w : Plane → ℝ} {e p : Plane → Plane}
    (hF : IsFrameSol δ z ℓ ρ k e σ c₁ w p) {θ : Plane → ℝ} (hθ : IsCutoff B θ) (hN : N ≤ ℓ)
    (ht : IsTest (openSquare z N) θ) :
    IntegrableOn (fun x => w x * ⟪∇ θ x, flux ρ k p x⟫) (openSquare z N) ∧
    IntegrableOn (fun x => w x * ⟪θ x • e x, p x⟫) (openSquare z N) ∧
    IntegrableOn (fun x => w x ^ 2 * ⟪e x, ∇ θ x⟫) (openSquare z N) ∧
    ∫ x in openSquare z N, θ x * w x ^ 2 ≤ ∫ x in openSquare z N,
      (-(w x * ⟪∇ θ x, flux ρ k p x⟫) - c₁ * (w x * ⟪θ x • e x, p x⟫) -
        c₁ * (w x ^ 2 * ⟪e x, ∇ θ x⟫)) := by
  have hsub := Hoelder.openSquare_mono z hN
  have ho := Norms.isOpen_openSquare z N
  have hw := hF.isH1.mono ho hsub
  have hc := hF.coeff.mono hsub
  have hfl := hc.memLp_flux hw.gradMemLp
  have hem := hF.meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hes : ∀ᵐ x ∂volume.restrict (openSquare z N), ‖e x‖ ≤ δ :=
    (ae_restrict_iff' ho.measurableSet).2 (.of_forall fun x hx => hF.sup x (hsub hx))
  have hwe : MemLp (fun x => w x • e x) 2 (volume.restrict (openSquare z N)) :=
    MemLp.of_le_mul (c := δ) hw.memLp (hw.memLp.aestronglyMeasurable.smul hem)
      (hes.mono fun x hx => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hwg : MemLp (fun x => w x • ∇ θ x) 2 (volume.restrict (openSquare z N)) :=
    MemLp.of_le_mul (c := B) hw.memLp
      (hw.memLp.aestronglyMeasurable.smul hθ.cont.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hθ.grad x) (norm_nonneg _))
  have hθw := Bg.H1Cutoff.proof _ ho _ _ _ hw ht
  have hθ1 : ∀ x, ‖θ x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.nonneg x)]; exact hθ.le_one x
  have hθwe : MemLp (fun x => w x • θ x • e x) 2 (volume.restrict (openSquare z N)) :=
    MemLp.of_le_mul (c := 1) hwe
      (hw.memLp.aestronglyMeasurable.smul (hθ.cont'.aestronglyMeasurable.smul hem))
      (.of_forall fun x => by
        rw [smul_comm, norm_smul]
        exact mul_le_mul_of_nonneg_right (hθ1 x) (norm_nonneg _))
  have i1 : IntegrableOn (fun x => w x * ⟪∇ θ x, flux ρ k p x⟫) (openSquare z N) := by
    simpa only [real_inner_smul_left] using! Norms.integrable_inner hwg hfl
  have i2 : IntegrableOn (fun x => w x * ⟪θ x • e x, p x⟫) (openSquare z N) := by
    simpa only [real_inner_smul_left (θ _ • e _)] using! Norms.integrable_inner hθwe hw.gradMemLp
  have i3 : IntegrableOn (fun x => w x ^ 2 * ⟪e x, ∇ θ x⟫) (openSquare z N) := by
    refine (Norms.integrable_inner hwe hwg).congr (.of_forall fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right]; ring
  refine ⟨i1, i2, i3, ?_⟩
  have hsol := isPerturbedSol_mono (Norms.isOpen_openSquare z ℓ).measurableSet hsub hF.sol
  have g1 : MemLp (fun x => (c₁ * w x) • e x + (0 : Plane → Plane) x) 2
      (volume.restrict (openSquare z N)) := by
    simpa [mul_smul] using! hwe.const_smul c₁
  have g2 : MemLp (fun x => 0 * ⟪e x, p x⟫ + -1 * w x) 2 (volume.restrict (openSquare z N)) := by
    simpa using! hw.memLp.neg
  have key := Bg.WeakSolH10.proof (openSquare z N) ρ k _ p _ ho hc g1 g2 hw.gradMemLp hsol _ _ hθw
  have j1 : Integrable (fun x => ⟪flux ρ k p x, θ x • p x + w x • ∇ θ x⟫)
      (volume.restrict (openSquare z N)) := Norms.integrable_inner hfl hθw.gradMemLp
  have j2 : Integrable (fun x => (0 * ⟪e x, p x⟫ + -1 * w x) * (θ x * w x) -
      ⟪(c₁ * w x) • e x + (0 : Plane → Plane) x, θ x • p x + w x • ∇ θ x⟫)
      (volume.restrict (openSquare z N)) :=
    (g2.integrable_mul hθw.memLp).sub (Norms.integrable_inner g1 hθw.gradMemLp)
  have j3 : Integrable (fun x => θ x * w x ^ 2) (volume.restrict (openSquare z N)) :=
    (hw.memLp.integrable_mul hθw.memLp).congr (.of_forall fun x => by
      simp only [Pi.mul_apply]; ring)
  have hF' : Integrable (fun x => -(w x * ⟪∇ θ x, flux ρ k p x⟫) - c₁ * (w x * ⟪θ x • e x, p x⟫) -
      c₁ * (w x ^ 2 * ⟪e x, ∇ θ x⟫)) (volume.restrict (openSquare z N)) :=
    (i1.neg.sub (i2.const_mul c₁)).sub (i3.const_mul c₁)
  rw [← sub_nonneg, ← integral_sub hF' j3]
  have e1 : ∀ᵐ x ∂volume.restrict (openSquare z N), 0 ≤ ρ x := by
    obtain ⟨M, hM, h⟩ := hc.bounds
    exact h.mono fun x hx => (inv_nonneg.2 hM.le).trans hx.1
  calc (0 : ℝ) = ∫ x in openSquare z N, (((0 * ⟪e x, p x⟫ + -1 * w x) * (θ x * w x) -
      ⟪(c₁ * w x) • e x + (0 : Plane → Plane) x, θ x • p x + w x • ∇ θ x⟫) -
        ⟪flux ρ k p x, θ x • p x + w x • ∇ θ x⟫) := by
        rw [integral_sub j2 j1, key, sub_self]
    _ ≤ _ := by
        refine integral_mono_ae (j2.sub j1) (hF'.sub j3) (e1.mono fun x hx => ?_)
        have h3 : 0 ≤ θ x * (ρ x * ‖p x‖ ^ 2) := mul_nonneg (hθ.nonneg x) (by positivity)
        rw [← DirichletAux.inner_flux_self p x] at h3
        have h4 := real_inner_comm (∇ θ x) (flux ρ k p x)
        simp only [Pi.zero_apply, add_zero, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, h4] at h3 ⊢
        rw [← sub_nonneg]
        refine h3.trans (le_of_eq ?_)
        ring

end PlanarDrift.FlowSquare

end
