module

public import PlanarDrift.Proofs.Model.Resolvent.Solves
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Resolvent.Unique` for `𝓛` (`u.model.energy`). At the base length `Λ = r⁻² + 16η²` the form is
coercive, so that a solution of `(Λ+𝓛)d = 0` of small exponential growth vanishes, by the inequality
of Caccioppoli in a chain of squares. A solution of `(r⁻²+𝓛)u = 0` solves `(Λ+𝓛)u = 16η² u`, hence
it is the resolvent at the base length of a multiple of itself, which is a contraction in the
supremum norm with the weight. No maximum principle and no mollification is needed. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η Λ : ℝ} {b : Plane → Plane}

theorem energy_pointwise (hB : IsBase η Λ b) (x p g : Plane) (χ v : ℝ) :
    Λ / 2 * (χ ^ 2 * v ^ 2) - 2 * ‖g‖ ^ 2 * v ^ 2 ≤
      ⟪p, (χ * χ) • p + v • (χ • g + χ • g)⟫ + (η * ⟪b x, p⟫ + Λ * v) * (χ * χ * v) := by
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : |χ * v * ⟪p, g⟫| ≤ |χ| * ‖p‖ * (‖g‖ * |v|) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |χ| * |v| * (‖p‖ * ‖g‖) := mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm p g) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have h2 : |η * χ ^ 2 * v * ⟪b x, p⟫| ≤ χ ^ 2 * (‖p‖ * (η * |v|)) := by
    have h3 : |⟪b x, p⟫| ≤ ‖p‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hB.norm_le x))
    have := hB.eta_nonneg
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg this, abs_of_nonneg (sq_nonneg χ)]
    calc _ ≤ η * χ ^ 2 * |v| * ‖p‖ := mul_le_mul_of_nonneg_left h3
          (mul_nonneg (mul_nonneg this (sq_nonneg χ)) (abs_nonneg v))
      _ = _ := by ring
  have h4 := neg_le_of_abs_le h1
  have h5 := neg_le_of_abs_le h2
  have h6 : 2 * (|χ| * ‖p‖ * (‖g‖ * |v|)) ≤ χ ^ 2 * ‖p‖ ^ 2 / 2 + 2 * ‖g‖ ^ 2 * v ^ 2 := by
    have := two_mul_le_add_sq (|χ| * ‖p‖) (2 * (‖g‖ * |v|))
    simp only [mul_pow, sq_abs] at this ⊢
    linear_combination (1 / 2 : ℝ) * this
  have h7 : χ ^ 2 * (‖p‖ * (η * |v|)) ≤ χ ^ 2 * (‖p‖ ^ 2 / 2 + Λ / 32 * v ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg χ)
    have h := two_mul_le_add_sq ‖p‖ (η * |v|)
    rw [mul_pow, sq_abs] at h
    linear_combination (1 / 2 : ℝ) * h
      + (1 / 32 : ℝ) * mul_le_mul_of_nonneg_right hB.small (sq_nonneg v)
  have h8 : 0 ≤ Λ * (χ ^ 2 * v ^ 2) :=
    mul_nonneg hB.pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linear_combination 2 * h4 + h5 + h6 + h7 + (15 / 32 : ℝ) * h8

theorem memLp_drift {U : Set Plane} {p : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (fun x => ⟪b x, p x⟫) 2 (volume.restrict U) :=
  hp.of_le (hb.aestronglyMeasurable.inner hp.aestronglyMeasurable)
    (.of_forall fun x => (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb1 x)))

/-- The inequality of Caccioppoli for `(Λ+𝓛)d = 0`. -/
theorem energy_step (hB : IsBase η Λ b) {U S : Set Plane} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {d : Plane → ℝ} {g : Plane → Plane} (hd : IsH1 U d g)
    (hw : IsWeakDriftSol U η b Λ 0 d g) {χ : Plane → ℝ} {D : ℝ}
    (hχ : IsTest U χ) (hχ1 : ∀ x ∈ S, χ x = 1) (hD : ∀ x, ‖∇ χ x‖ ≤ D) :
    ∫ x in S, d x ^ 2 ≤ 4 * D ^ 2 / Λ * ∫ x in U, d x ^ 2 := by
  have hχ2 : IsTest U fun x => χ x * χ x := hχ.smooth_mul hχ.contDiff
  have hT := hd.mul_cutoff hU hχ2
  have mb : MemLp (fun x => η * ⟪b x, g x⟫ + Λ * d x) 2 (volume.restrict U) :=
    ((memLp_drift hB.meas hB.norm_le hd.gradMemLp).const_mul η).add (hd.memLp.const_mul Λ)
  have key := DirichletAux.eq_of_isTest (g := 0) (q := 0) hd.gradMemLp MemLp.zero mb MemLp.zero
    (fun φ hφ => (hw φ hφ).trans
      (by simp only [Pi.zero_apply, inner_zero_left, sub_zero])) hT
  have im : Integrable (fun x => d x ^ 2) (volume.restrict U) := hd.memLp.integrable_sq
  have im2 : Integrable (fun x => χ x ^ 2 * d x ^ 2) (volume.restrict U) := by
    simpa only [mul_pow] using (Spaces.memLp_test_mul hχ hd.memLp).integrable_sq
  have hle : ∫ x in U, (Λ / 2 * (χ x ^ 2 * d x ^ 2) - 2 * D ^ 2 * d x ^ 2) ≤
      ∫ x in U, (⟪g x, (χ x * χ x) • g x + d x • ∇ (fun x => χ x * χ x) x⟫ +
        (η * ⟪b x, g x⟫ + Λ * d x) * (χ x * χ x * d x)) := by
    refine integral_mono ((im2.const_mul _).sub (im.const_mul _))
      ((DirichletAux.integrable_inner hd.gradMemLp hT.gradMemLp).add
        (mb.integrable_mul hT.memLp)) fun x => ?_
    have h2 : ∇ (fun x => χ x * χ x) x = χ x • ∇ χ x + χ x • ∇ χ x :=
      Spaces.gradient_mul (hχ.differentiable x) (hχ.differentiable x)
    simp only [h2]
    refine le_trans ?_ (energy_pointwise hB x (g x) (∇ χ x) (χ x) (d x))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hD x) 2) zero_le_two) (sq_nonneg _)) _
  rw [key] at hle
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at hle
  rw [integral_sub (im2.const_mul _) (im.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  have h4 : ∫ x in S, d x ^ 2 ≤ ∫ x in U, χ x ^ 2 * d x ^ 2 := by
    calc _ = ∫ x in S, χ x ^ 2 * d x ^ 2 :=
          setIntegral_congr_fun hS fun x hx => by simp [hχ1 x hx]
      _ ≤ _ := setIntegral_mono_set im2 (.of_forall fun x => by positivity)
          (.of_forall hSU)
  have hp := hB.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h4 hp.le, hle]

theorem isH1_square {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc univ u p) (z : Plane)
    (l : ℝ) : IsH1 (openSquare z l) u p := h z l (subset_univ _)

theorem isH1Loc_of_contDiff {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) : IsH1Loc univ v (∇ v) := by
  intro z l _
  have hg : Continuous (∇ v) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hv.continuous_fderiv one_ne_zero)
  have hc := (Spaces.isBounded_openSquare z l).isCompact_closure
  have hm : ∀ {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] {f : Plane → E},
      Continuous f → MemLp f 2 (volume.restrict (openSquare z l)) := by
    intro E _ _ f hf
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    have := Spaces.isFiniteMeasure_openSquare z l
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem (Spaces.isOpen_openSquare z l).measurableSet
      fun x hx => hC x (subset_closure hx)
  exact Bg.H1OfContDiff.proof _ (Spaces.isOpen_openSquare z l) v hv.contDiffOn
    (hm hv.continuous) (hm hg)

/-- Solutions of `(Λ+𝓛)d = 0` of small exponential growth vanish. -/
theorem exists_energy_unique : ∃ c : ℝ, 0 < c ∧ ∀ (η Λ : ℝ) (b : Plane → Plane), IsBase η Λ b →
    ∀ (d : Plane → ℝ) (g : Plane → Plane) (z : Plane) (B κ : ℝ), IsH1Loc univ d g →
    0 ≤ κ → κ ≤ c * √Λ → (∀ᵐ x, |d x| ≤ B * Real.exp (κ * ‖x - z‖)) →
    IsWeakDriftSol univ η b Λ 0 d g → d =ᵐ[volume] 0 := by
  obtain ⟨C, hC⟩ := Bg.Cutoff.proof
  set C₁ := max (C 1) 1 with hC₁
  have hC1 : 0 < C₁ := lt_max_of_lt_right one_pos
  set L₀ := 2 * C₁ * Real.exp 1 with hL₀
  have hL0 : 0 < L₀ := by positivity
  refine ⟨(2 * L₀)⁻¹, by positivity, fun η Λ b hB d g z B κ hd hκ hκc hdB hw => ?_⟩
  have hs : 0 < √Λ := Real.sqrt_pos.2 hB.pos
  have hB0 : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hdB.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  set L := L₀ / √Λ with hL
  have hL1 : 0 < L := by positivity
  have hκL : 2 * (κ * L) ≤ 1 := by
    calc 2 * (κ * L) ≤ 2 * ((2 * L₀)⁻¹ * √Λ * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκc hL1.le) zero_le_two
      _ = 1 := by rw [hL]; field_simp
  set J : ℝ → ℝ := fun l => ∫ x in openSquare z l, d x ^ 2 with hJ
  have step : ∀ l, 0 ≤ l → J l ≤ Real.exp (-2) * J (l + L) := by
    intro l hl
    have hlL : l ≤ l + L := le_add_of_nonneg_right hL1.le
    obtain ⟨χ, h1, -, h3, h4⟩ := hC z l (l + L) hl (lt_add_of_pos_right l hL1)
    have h5 := energy_step hB (Spaces.isOpen_openSquare z (l + L))
      (Spaces.isOpen_openSquare z l).measurableSet
      (fun x hx i => (hx i).trans_le (div_le_div_of_nonneg_right hlL zero_le_two))
      (isH1_square hd z _) (weak_restrict hw) h1
      (fun x hx => h3 x fun i => (hx i).le) (D := C₁ / L) fun x => by
        have h6 := h4 1 x
        rw [← Basic.norm_gradient_eq_iteratedFDeriv, pow_one, add_sub_cancel_left] at h6
        exact h6.trans (div_le_div_of_nonneg_right (le_max_left _ _) hL1.le)
    refine h5.trans (le_of_eq ?_)
    congr 1
    have h7 : √Λ ^ 2 = Λ := Real.sq_sqrt hB.pos.le
    have h8 : Real.exp (-2) * Real.exp 1 ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h9 : C₁ / L = √Λ / (2 * Real.exp 1) := by
      rw [hL, hL₀, div_div_eq_mul_div, mul_comm 2 C₁, mul_assoc, mul_div_mul_left _ _ hC1.ne']
    rw [h9, div_pow, mul_pow, h7, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_div_assoc,
      mul_div_mul_left _ _ four_ne_zero, div_right_comm, div_self hB.pos.ne', one_div]
    exact (eq_inv_of_mul_eq_one_left h8).symm
  have hJ0 : ∀ l, 0 ≤ J l := fun l => integral_nonneg fun x => sq_nonneg _
  have iter : ∀ (n : ℕ) (l : ℝ), 0 ≤ l → J l ≤ Real.exp (-2) ^ n * J (l + n * L) := by
    intro n
    induction n with
    | zero => intro l _; simp
    | succ n ih =>
      intro l hl
      refine (step l hl).trans ?_
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (ih (l + L) (add_nonneg hl hL1.le)).trans_eq ?_
      rw [Nat.cast_succ, add_one_mul, add_assoc, add_comm L]
  have bound : ∀ l, 0 ≤ l → J l ≤ B ^ 2 * Real.exp (2 * κ * l) * l ^ 2 := by
    intro l hl
    have h := norm_setIntegral_le_of_norm_le_const_ae' (f := fun x => d x ^ 2)
      (C := B ^ 2 * Real.exp (2 * κ * l))
      (Spaces.volume_openSquare_ne_top z l).lt_top ?_
    · rw [Hoelder.volume_real_openSquare z hl] at h
      exact (le_abs_self _).trans h
    · filter_upwards [hdB] with x hx hxl
      have h1 := Basic.norm_sub_le_of_mem hxl
      rw [Real.norm_eq_abs, abs_pow]
      calc |d x| ^ 2 ≤ (B * Real.exp (κ * ‖x - z‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = B ^ 2 * Real.exp (2 * κ * ‖x - z‖) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hκ))) (sq_nonneg _)
  have zero : ∀ l, 0 ≤ l → J l = 0 := by
    intro l hl
    refine le_antisymm ?_ (hJ0 l)
    have h1 : ∀ n : ℕ, J l ≤ B ^ 2 * Real.exp (2 * κ * l) * (l + L) ^ 2 * Real.exp 1 *
        (((n : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) + 1))) := by
      intro n
      refine (iter n l hl).trans ?_
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h0 : 0 ≤ l + n * L := add_nonneg hl (mul_nonneg hn hL1.le)
      calc _ ≤ Real.exp (-2) ^ n * (B ^ 2 * Real.exp (2 * κ * (l + n * L)) * (l + n * L) ^ 2) :=
            mul_le_mul_of_nonneg_left (bound _ h0) (pow_nonneg (Real.exp_pos _).le _)
        _ = B ^ 2 * (Real.exp (-2) ^ n * Real.exp (2 * κ * (l + n * L))) * (l + n * L) ^ 2 := by
            ring
        _ ≤ B ^ 2 * (Real.exp (2 * κ * l) * Real.exp (-(n : ℝ))) *
            ((l + L) * ((n : ℝ) + 1)) ^ 2 := by
            have e1 : Real.exp (-2) ^ n * Real.exp (2 * κ * (l + n * L)) ≤
                Real.exp (2 * κ * l) * Real.exp (-(n : ℝ)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              linarith only [mul_le_mul_of_nonneg_left hκL hn]
            have e2 : l + n * L ≤ (l + L) * ((n : ℝ) + 1) := by
              linarith only [mul_nonneg hl hn, hL1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (sq_nonneg B))
              (pow_le_pow_left₀ h0 e2 2) (sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = _ := by
            have : Real.exp (-(n : ℝ)) = Real.exp 1 * Real.exp (-((n : ℝ) + 1)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]; ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 := h2.const_mul (B ^ 2 * Real.exp (2 * κ * l) * (l + L) ^ 2 * Real.exp 1)
    rw [mul_zero] at h3
    exact ge_of_tendsto' h3 h1
  have hsq : ∀ n : ℕ, ∀ᵐ x, x ∈ openSquare z n → d x = 0 := by
    intro n
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (d x))
      (isH1_square hd z n).memLp.integrable_sq).1 (zero n (Nat.cast_nonneg n))
    have h2 := (ae_restrict_iff' (Spaces.isOpen_openSquare z n).measurableSet).1 h1
    filter_upwards [h2] with x hx hxn
    exact pow_eq_zero_iff two_ne_zero |>.1 (hx hxn)
  filter_upwards [ae_all_iff.2 hsq] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x - z‖)
  refine hx n fun i => ?_
  have := PiLp.norm_apply_le (x - z) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at this
  linarith only [this, hn]

end PlanarDrift.Res
