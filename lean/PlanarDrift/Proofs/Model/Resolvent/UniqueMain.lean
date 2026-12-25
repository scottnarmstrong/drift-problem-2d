module

public import PlanarDrift.Proofs.Model.Resolvent.UniqueDrift

/-! `Resolvent.Unique` for `𝓛`, for every `r` (`u.model.energy`), from the uniqueness at the base
length and a contraction. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η r θ θ' : ℝ} {b : Plane → Plane}

theorem _root_.PlanarDrift.IsTest.exists_square {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    ∃ R : ℝ, 0 < R ∧ IsTest (openSquare 0 R) φ := by
  obtain ⟨R, hR, h⟩ := Spaces.exists_subset_openSquare hφ.compact.isBounded
  exact ⟨R, hR, hφ.contDiff, hφ.compact, h⟩

/-- An equation in all squares is an equation in the plane. -/
theorem weak_of_squares {f u : Plane → ℝ} {p : Plane → Plane}
    (h : ∀ l : ℝ, 0 < l → IsWeakDriftSol (openSquare 0 l) η b θ f u p) :
    IsWeakDriftSol univ η b θ f u p := by
  intro φ hφ
  obtain ⟨R, hR, hφR⟩ := hφ.exists_square
  have h1 := h R hR φ hφR
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφR.eq_zero_of_notMem hx, hφR.gradient_eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφR.eq_zero_of_notMem hx, mul_zero]] at h1
  rw [setIntegral_univ, setIntegral_univ, h1]

/-- The difference of two solutions, with a change of the mass. -/
theorem weak_sub (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {U : Set Plane}
    {f f' u v : Plane → ℝ} {p q : Plane → Plane} (hu : IsH1 U u p) (hv : IsH1 U v q)
    (hf : MemLp f 2 (volume.restrict U)) (hf' : MemLp f' 2 (volume.restrict U))
    (h : IsWeakDriftSol U η b θ f u p) (h' : IsWeakDriftSol U η b θ' f' v q) :
    IsWeakDriftSol U η b θ' (fun x => f x + (θ' - θ) * u x - f' x) (u - v) (p - q) := by
  intro φ hφ
  have hφ2 := hφ.memLp 2 (volume.restrict U)
  have hφg := hφ.memLp_gradient 2 (volume.restrict U)
  have key : ∀ {w : Plane → ℝ} {g : Plane → Plane} (τ : ℝ), IsH1 U w g →
      Integrable (fun x => ⟪g x, ∇ φ x⟫ + (η * ⟪b x, g x⟫ + τ * w x) * φ x)
        (volume.restrict U) := fun {w g} τ hw =>
    (DirichletAux.integrable_inner hw.gradMemLp hφg).add
      ((((memLp_drift hb hb1 hw.gradMemLp).const_mul η).add
        (hw.memLp.const_mul τ)).integrable_mul hφ2)
  have i1 := key θ hu
  have i2 := key θ' hv
  have i3 : Integrable (fun x => (θ' - θ) * u x * φ x) (volume.restrict U) :=
    (hu.memLp.const_mul (θ' - θ)).integrable_mul hφ2
  have i4 : Integrable (fun x => f x * φ x) (volume.restrict U) := hf.integrable_mul hφ2
  have i5 : Integrable (fun x => f' x * φ x) (volume.restrict U) := hf'.integrable_mul hφ2
  have i13 : Integrable (fun x => ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x +
      (θ' - θ) * u x * φ x) (volume.restrict U) := i1.add i3
  have i43 : Integrable (fun x => f x * φ x + (θ' - θ) * u x * φ x) (volume.restrict U) :=
    i4.add i3
  calc _ = ∫ x in U, ((⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x +
          (θ' - θ) * u x * φ x) - (⟪q x, ∇ φ x⟫ + (η * ⟪b x, q x⟫ + θ' * v x) * φ x)) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
        ring
    _ = (∫ x in U, f x * φ x) + (∫ x in U, (θ' - θ) * u x * φ x) - ∫ x in U, f' x * φ x := by
        rw [integral_sub i13 i2, integral_add i1 i3, h φ hφ, h' φ hφ]
    _ = _ := by
        rw [← integral_add i4 i3, ← integral_sub i43 i5]
        refine integral_congr_ae (.of_forall fun x => ?_)
        ring

theorem _root_.PlanarDrift.IsH1Loc.sub {u v : Plane → ℝ} {p q : Plane → Plane}
    (hu : IsH1Loc univ u p) (hv : IsH1Loc univ v q) : IsH1Loc univ (u - v) (p - q) :=
  fun z l h => (hu z l h).sub (hv z l h)

theorem aestronglyMeasurable_of_isH1Loc {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1Loc univ u p) : AEStronglyMeasurable u volume := by
  have h1 : (⋃ n : ℕ, openSquare (0 : Plane) n) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x‖)
    refine ⟨n, fun i => ?_⟩
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  rw [← Measure.restrict_univ (μ := volume), ← h1, aestronglyMeasurable_iUnion_iff]
  exact fun n => (isH1_square hu 0 n).memLp.aestronglyMeasurable

/-- `e^{ta} ≤ 1 - t + t e^a`, so that exponential moments are close to one for small rates. -/
theorem exp_mul_le {t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * a) ≤ 1 + t * Real.exp a := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ a) (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  linarith

/-- Uniqueness for `(r⁻²+𝓛)u = 0`. -/
theorem exists_unique_drift (A : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η →
    0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane) (z : Plane) (B : ℝ), IsH1Loc univ u p →
    (∀ᵐ x, |u x| ≤ B * Real.exp (c * ‖x - z‖ / r)) →
    IsWeakDriftSol univ η b (r ^ 2)⁻¹ 0 u p → u =ᵐ[volume] 0 := by
  obtain ⟨Cs, cs, hcs, hS⟩ := Resolvent.Solves.proof (1 / 4)
  obtain ⟨C₁, c₁, hc₁, hL⟩ := Resolvent.Law.proof (1 / 4)
  obtain ⟨c₀, hc₀, -, hG⟩ := exists_grad_weight
  obtain ⟨ce, hce, hE⟩ := exists_energy_unique
  set θ₀ := (1 + 16 * A ^ 2)⁻¹ with hθ₀
  have hA2 : 0 ≤ 16 * A ^ 2 := mul_nonneg (by norm_num) (sq_nonneg A)
  have hA1 : 0 < 1 + 16 * A ^ 2 := add_pos_of_pos_of_nonneg one_pos hA2
  have hθ0 : 0 < θ₀ := inv_pos.2 hA1
  have hθ1 : θ₀ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hA2)
  set t := θ₀ / (2 * (|C₁| + 1)) with ht
  have hC1 : 0 < |C₁| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have ht0 : 0 < t := div_pos hθ0 (mul_pos two_pos hC1)
  have htC : t * |C₁| ≤ θ₀ / 2 := by
    calc t * |C₁| ≤ t * (|C₁| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht0.le
      _ = _ := by rw [ht, div_mul_eq_div_div, div_mul_cancel₀ _ hC1.ne']
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one₀ (mul_pos two_pos hC1)]
    linarith only [abs_nonneg C₁, hθ1]
  set c := min (min cs c₀) (min ce (t * c₁)) with hc
  have hc0 : 0 < c := lt_min (lt_min hcs hc₀) (lt_min hce (mul_pos ht0 hc₁))
  have cc1 : c ≤ cs := (min_le_left _ _).trans (min_le_left _ _)
  have cc2 : c ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have cc3 : c ≤ ce := (min_le_right _ _).trans (min_le_left _ _)
  have cc4 : c ≤ t * c₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, fun η r b hη hr hA hb hb1 u p z B hu huB hw => ?_⟩
  have hD := IsData.of_length hη hr hb hb1
  have hBase := hD.isBase
  set Λ := (r ^ 2)⁻¹ + 16 * η ^ 2 with hΛ
  have hΛ0 : 0 < Λ := hBase.pos
  have hsq : 0 < √Λ := Real.sqrt_pos.2 hΛ0
  set s := (√Λ)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hsq
  have hsΛ : (s ^ 2)⁻¹ = Λ := by rw [hs, inv_pow, inv_inv, Real.sq_sqrt hΛ0.le]
  have hsr : s ≤ r := by
    rw [hs]
    refine inv_le_of_inv_le₀ hr (Real.le_sqrt_of_sq_le ?_)
    rw [inv_pow, hΛ]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg η))
  have hηs : η * s ≤ 1 / 4 := by
    rw [hs, ← div_eq_mul_inv, div_le_iff₀ hsq]
    linarith only [hBase.eta_le]
  set κ := c / r with hκ
  have hκ0 : 0 < κ := div_pos hc0 hr
  set c' := κ * s with hc'
  have hc'0 : 0 < c' := mul_pos hκ0 hs0
  have hc'c : c' ≤ c := by
    rw [hc', hκ, div_mul_eq_mul_div, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hsr hc0.le
  have e1 : ∀ x : Plane, c' * ‖x - z‖ / s = κ * ‖x - z‖ := fun x => by rw [hc']; field_simp
  have e2 : ∀ x : Plane, c * ‖x - z‖ / r = κ * ‖x - z‖ := fun x => by rw [hκ]; ring
  simp only [e2] at huB
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := huB.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  have hRate : IsRate η s b (1 + t * |C₁|) c' := by
    refine ⟨add_nonneg zero_le_one (mul_nonneg ht0.le (abs_nonneg _)), hc'0,
      fun x => ?_, fun Λ κ hΛ hκ hκc =>
      hG Λ κ hΛ hκ (hκc.trans (by gcongr; exact hc'c.trans cc2))⟩
    obtain ⟨-, h2⟩ := hL η s b hη hs0 hηs hb hb1
    obtain ⟨hP, h3⟩ := h2 x
    calc _ ≤ ∫⁻ y, (1 + ENNReal.ofReal t * ENNReal.ofReal (Real.exp (c₁ * ‖y - x‖ / s)))
          ∂(resolventLaw η b s x) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg ht0.le (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (exp_mul_le ht0.le ht1))
          rw [← mul_div_assoc, ← mul_assoc]
          gcongr
          exact hc'c.trans cc4
      _ = 1 + ENNReal.ofReal t *
          ∫⁻ y, ENNReal.ofReal (Real.exp (c₁ * ‖y - x‖ / s)) ∂(resolventLaw η b s x) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ 1 + ENNReal.ofReal t * ENNReal.ofReal |C₁| := by
          gcongr
          exact h3.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
      _ = _ := by
          rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg ht0.le (abs_nonneg _))]
  -- the contraction factor
  set m := 16 * η ^ 2 / Λ with hm
  have hm0 : 0 ≤ m := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg η)) hΛ0.le
  have hm1 : m ≤ 1 - θ₀ := by
    have h1 : θ₀ * Λ ≤ (r ^ 2)⁻¹ := by
      rw [hθ₀, inv_mul_le_iff₀ hA1, hΛ]
      have h2 : (η * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hη hr.le) hA 2
      calc (r ^ 2)⁻¹ + 16 * η ^ 2 = (1 + 16 * (η * r) ^ 2) * (r ^ 2)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by norm_num)))
            (inv_nonneg.2 (sq_nonneg r))
    rw [hm, div_le_iff₀ hΛ0]
    linarith only [h1, hΛ]
  set ρ := 1 - θ₀ / 2 with hρ
  have hρm : (1 + t * |C₁|) * m ≤ ρ := by
    calc (1 + t * |C₁|) * m ≤ (1 + θ₀ / 2) * (1 - θ₀) :=
          mul_le_mul (add_le_add le_rfl htC) hm1 hm0
            (add_nonneg zero_le_one (div_nonneg hθ0.le zero_le_two))
      _ ≤ ρ := by
          rw [hρ]
          linarith only [sq_nonneg θ₀]
  have hρ0 : 0 ≤ ρ := by linarith only [hρ, hθ1]
  have hum := aestronglyMeasurable_of_isH1Loc hu
  set f : Plane → ℝ := fun x => m * u x with hf
  have hfm : AEStronglyMeasurable f volume := hum.const_mul m
  set v := resolventMean η b s f with hv
  have hvb : ∀ N : ℝ, 0 ≤ N → (∀ᵐ x, |u x| ≤ N * Real.exp (κ * ‖x - z‖)) →
      ∀ x, |v x| ≤ ρ * N * Real.exp (κ * ‖x - z‖) := by
    intro N hN hx x
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_measurable_rep (f := f) hfm
      (w := fun x => m * N * Real.exp (c' * ‖x - z‖ / s)) (by fun_prop)
      (fun x => mul_nonneg (mul_nonneg hm0 hN) (Real.exp_pos _).le) (hx.mono fun x hx => by
        rw [hf, e1, abs_mul, abs_of_nonneg hm0, mul_assoc]; gcongr)
    have h1 := (abs_resolventMean_le hs0 hRate hg1 (mul_nonneg hm0 hN) z hg2 x).2
    rw [← resolventMean_congr hg3, e1] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hρm hN
  obtain ⟨-, v1, -, v3⟩ := hS η s b hη hs0 hηs hb hb1 f z (m * B) hfm
    (huB.mono fun x hx => by
      rw [hf, abs_mul, abs_of_nonneg hm0, mul_assoc]
      gcongr
      refine hx.trans ?_
      gcongr
      rw [hκ, div_mul_eq_mul_div]
      gcongr)
  rw [hsΛ] at v3
  have hv1 := isH1Loc_of_contDiff v1
  have hd : u - v =ᵐ[volume] 0 := by
    refine hE η Λ b hBase _ _ z (B + ρ * B) κ (hu.sub hv1) hκ0.le ?_ ?_ ?_
    · rw [hκ, div_eq_mul_inv]
      have : r⁻¹ ≤ √Λ := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [inv_pow, hΛ]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg η))
      exact mul_le_mul cc3 this (inv_nonneg.2 hr.le) hce.le
    · filter_upwards [huB] with x hx
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add hx (hvb B hB huB x))
    · refine weak_of_squares fun l hl => ?_
      have hu2 := isH1_square hu 0 l
      have := weak_sub (θ := (r ^ 2)⁻¹) (θ' := Λ) hb hb1 hu2 (isH1_square hv1 0 l) MemLp.zero
        ((hu2.memLp.const_mul m).const_mul Λ) (weak_restrict hw) (weak_restrict v3)
      refine fun φ hφ => (this φ hφ).trans (integral_congr_ae (.of_forall fun x => ?_))
      have e3 : Λ * (m * u x) = 16 * η ^ 2 * u x := by rw [hm]; field_simp
      simp only [Pi.zero_apply, e3]
      rw [hΛ]
      ring
  have huv : ∀ᵐ x, u x = v x := hd.mono fun x hx => sub_eq_zero.1 hx
  have key : ∀ n : ℕ, ∀ᵐ x, |u x| ≤ ρ ^ n * B * Real.exp (κ * ‖x - z‖) := by
    intro n
    induction n with
    | zero => simpa using huB
    | succ n ih =>
      filter_upwards [huv] with x hx
      rw [hx, pow_succ', mul_assoc ρ]
      exact hvb _ (by positivity) ih x
  filter_upwards [ae_all_iff.2 key] with x hx
  have hl : Tendsto (fun n : ℕ => ρ ^ n * B * Real.exp (κ * ‖x - z‖)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
      (by linarith only [hρ, hθ0])).mul_const B).mul_const
      (Real.exp (κ * ‖x - z‖))
    simpa using this
  exact abs_nonpos_iff.1 (ge_of_tendsto' hl hx)

end PlanarDrift.Res
