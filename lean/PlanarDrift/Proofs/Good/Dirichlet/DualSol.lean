module

public import PlanarDrift.Proofs.Good.Dirichlet.Weight
public import PlanarDrift.Proofs.Good.AssemblyHarnack

/-! The dual problem in the proof of Proposition 4.6 (§8.2, `docs/differences.md`,
V5): for `w ∈ H¹₀(U)` the solution `ψ ∈ H¹₀(U)` of `-Δψ = w dist^{-1/24}`, with the weighted bound
of `∇ψ` in `L²(U)` and its local bound of order `1/10`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WDir

variable {U : Set Plane}

lemma layer_two (hU : U ⊆ openSquare 0 1) : Lip.layer U 2 = U :=
  sep_eq_self_iff_mem_true.2 fun _ hx => (infDist_le_one hU hx).trans_lt (by norm_num)

/-- Hardy's inequality in `U`. -/
lemma exists_hardy_all (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s < 1) : ∃ C : ℝ, ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U ∧
      ∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ C * ∫ x in U, ‖p x‖ ^ 2 := by
  obtain ⟨C, -, h⟩ := Lip.exists_hardy Bg.LipH10Layer.proof hL h0 (h1.trans one_lt_two)
  refine ⟨C * 2 ^ (2 - s), fun v p hv => ?_⟩
  have := h v p hv 2 (by norm_num)
  rwa [layer_two hU] at this

/-- The weighted norm as an integral. -/
lemma l2_wt_eq {w : Plane → ℝ}
    (hi : IntegrableOn (fun x => infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x ^ 2) U) :
    l2 U (fun x => wt U x * ‖w x‖ₑ) =
      ENNReal.ofReal √(∫ x in U, infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x ^ 2) := by
  have h0 : ∀ x, 0 ≤ infDist x Uᶜ ^ (-(1 / 24) : ℝ) := fun x => Real.rpow_nonneg infDist_nonneg _
  have h1 : ∀ x, 0 ≤ infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x ^ 2 := fun x =>
    mul_nonneg (h0 x) (sq_nonneg _)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg h1) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall h1), l2]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [mul_pow, wt_sq, ENNReal.ofReal_mul (h0 x), ← sq_abs (w x), ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.enorm_eq_ofReal_abs]

/-- The solution of the dual problem. -/
lemma exists_dual (hL : IsLipschitzDomain U) (hU : U ⊆ openSquare 0 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH10 U w q → ∃ (ψ : Plane → ℝ) (r : Plane → Plane),
      IsH10 U ψ r ∧
      (∀ v p, IsH10 U v p →
        ∫ x in U, ⟪r x, p x⟫ = ∫ x in U, w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) * v x) ∧
      ENNReal.ofReal (∫ x in U, w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x) =
        l2 U (fun x => wt U x * ‖w x‖ₑ) ^ 2 ∧
      l2 U (fun x => wt U x * ‖r x‖ₑ) ≤ ENNReal.ofReal C * l2 U (fun x => wt U x * ‖w x‖ₑ) ∧
      ∀ (y : Plane) (l : ℝ), 0 < l → openSquare y (2 * l) ⊆ U →
        ENNReal.ofReal l * posNorm (1 / 10) y l r ≤ ENNReal.ofReal C *
          (l2 (openSquare y (2 * l)) (fun x => ‖r x‖ₑ) + ENNReal.ofReal l *
            l2 (openSquare y (2 * l)) (fun x => wt U x ^ 2 * ‖w x‖ₑ)) := by
  obtain ⟨K₁, hH1⟩ := exists_hardy_all hL hU (s := 1 / 24) (by norm_num) (by norm_num)
  obtain ⟨K₂, hH2⟩ := exists_hardy_all hL hU (s := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨K₃, hK₃⟩ := Bg.LipLayer.proof U hL (1 / 24) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hW⟩ := exists_weight
  obtain ⟨C₂, hC₂, hP⟩ := exists_pos_interior
  refine ⟨C₁ * √(max K₃ 1) + C₂, by positivity, fun w q hw => ?_⟩
  have hUo := hL.isOpen
  have hd : AEStronglyMeasurable (fun x => infDist x Uᶜ ^ (-(1 / 24) : ℝ)) (volume.restrict U) :=
    ((continuous_infDist_pt _).measurable.pow_const _).aestronglyMeasurable
  set g : Plane → ℝ := fun x => w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) with hg
  have hgm : MemLp g 2 (volume.restrict U) := by
    refine (memLp_two_iff_integrable_sq (hw.memLp.aestronglyMeasurable.mul hd)).2
      ((hH2 w q hw).1.congr (.of_forall fun x => ?_))
    change _ = (w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ^ 2
    rw [mul_pow, ← Real.rpow_natCast (infDist x Uᶜ ^ _), ← Real.rpow_mul infDist_nonneg,
      show (-(1 / 24) : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 12) by norm_num, mul_comm]
  have hi : IntegrableOn (fun x => w x ^ 2 * infDist x Uᶜ ^ (-(1 / 24) : ℝ)) U := by
    simpa only [mul_comm] using (hH1 w q hw).1
  have hc : IsCoeff U (1 : Plane → ℝ) 0 :=
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos,
      .of_forall fun x => by simp⟩
  obtain ⟨ψ, r, -, hψ, hsol, -⟩ := Bg.Dirichlet.proof U 1 0 0 hUo hL.isBounded hc le_rfl 0 0
    IsH1.zero 0 g MemLp.zero hgm
  simp only [Pi.zero_apply, sub_zero] at hψ
  have hmono : ∀ V ⊆ U, ∀ φ, IsTest V φ →
      ∫ x in V, ⟪r x, ∇ φ x⟫ = ∫ x in V, g x * φ x := fun V hV φ hφ => by
    have h := hsol.mono hUo.measurableSet hV φ hφ
    simp only [flux, Pi.one_apply, one_smul, Pi.zero_apply, zero_smul, sub_zero, zero_mul,
      inner_zero_left] at h
    exact h
  have heq := hmono U Subset.rfl
  have he : ∀ v p, IsH10 U v p →
      ∫ x in U, ⟪r x, p x⟫ = ∫ x in U, w x * infDist x Uᶜ ^ (-(1 / 24) : ℝ) * v x := fun v p hv =>
    Lip.eqn_isH10 hH1 hw.memLp.aestronglyMeasurable hi hψ.gradMemLp heq hv
  refine ⟨ψ, r, hψ, he, ?_, ?_, fun y l hl hs => ?_⟩
  · have h0 : 0 ≤ ∫ x in U, infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x ^ 2 :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg infDist_nonneg _) (sq_nonneg _)
    rw [l2_wt_eq (hH1 w q hw).1, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only []
    ring
  · set E := ∫ x in U, infDist x Uᶜ ^ (-(1 / 24) : ℝ) * w x ^ 2 with hE
    have hE0 : 0 ≤ E :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg infDist_nonneg _) (sq_nonneg _)
    have h1 := hW U hUo hU Plane r (1 - 1 / 24 / 2) (√(max K₃ 1) * √E) (by norm_num) (by norm_num)
      (by positivity) hψ.gradMemLp fun t ht => by
        refine (hK₃ w ψ r hw.memLp.aestronglyMeasurable hi hψ heq t ht).trans ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE0]
        have e : ∫ x in U, w x ^ 2 * infDist x Uᶜ ^ (-(1 / 24) : ℝ) = E := by
          simp only [hE, mul_comm]
        rw [e]
        calc K₃ * t ^ (1 - 1 / 24 / 2 : ℝ) * E ≤ max K₃ 1 * t ^ (1 - 1 / 24 / 2 : ℝ) * E := by
              gcongr; exact le_max_left _ _
          _ = _ := by ring
    rw [l2_wt_eq (hH1 w q hw).1, ← ENNReal.ofReal_mul (by positivity)]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (Real.sqrt_nonneg _)
  · have h1 := hP y l g ψ r hl (hgm.mono_measure (Measure.restrict_mono_set volume hs))
      (IsH1.mono (Norms.isOpen_openSquare _ _) hs hψ.toIsH1)
        (hmono _ hs)
    have e : ∀ x, ‖g x‖ₑ = wt U x ^ 2 * ‖w x‖ₑ := fun x => by
      rw [hg, enorm_mul, wt_sq, mul_comm, Real.enorm_eq_ofReal (Real.rpow_nonneg infDist_nonneg _)]
    simp only [e] at h1
    exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (by positivity))) le_rfl)

end PlanarDrift.WDir
