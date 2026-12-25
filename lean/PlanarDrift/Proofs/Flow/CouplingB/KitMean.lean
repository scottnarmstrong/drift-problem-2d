module

public import PlanarDrift.Proofs.Flow.CouplingB.KitOsc

/-! Steps 1 and 4 of Proposition 7.10, §7.6: the functional `⟨Ψ_0, ·⟩` in place of the
integral, and the function `x̂_1` in place of `x_1`, from `Flow.MeanSum.Stmt`. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowSeries (exists_mean norm_coord_le)

namespace PlanarDrift.CouplingB

/-- The functional `⟨Ψ_0, ·⟩` is linear and bounded. -/
theorem exists_meanFunctional {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (K : ℝ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (h : ∀ u, Summable fun x => Rm x u)
    {I : SourceSpace →L[ℝ] ℝ} {B : ℝ} (hB : ∀ u, |meanFunctional K Rm u - I u| ≤ B * ‖u‖) :
    ∃ ψ : SourceSpace →L[ℝ] ℝ, ∀ u, ψ u = meanFunctional K Rm u := by
  obtain ⟨J, hJ, -⟩ := exists_mean (l := (ℓ : ℝ)) (by exact_mod_cast hℓ)
  have e : ∀ u, meanFunctional K Rm u = (K ^ 2)⁻¹ * J (∑' x, Rm x u) := fun u => by
    rw [meanFunctional, J.map_tsum (h u)]
    simp only [hJ]
  let f : SourceSpace →ₗ[ℝ] ℝ :=
    { toFun := meanFunctional K Rm
      map_add' := fun u v => by
        simp only [e, map_add]
        rw [(h u).tsum_add (h v), map_add, mul_add]
      map_smul' := fun a u => by
        simp only [e, map_smul, RingHom.id_apply]
        rw [(h u).tsum_const_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨f.mkContinuous (‖I‖ + B) fun u => ?_, fun u => rfl⟩
  change |meanFunctional K Rm u| ≤ _
  have h1 := abs_add_le (meanFunctional K Rm u - I u) (I u)
  rw [sub_add_cancel] at h1
  have h2 := I.le_opNorm u
  rw [Real.norm_eq_abs] at h2
  linarith [hB u]

theorem exists_mean_approx (hS : Flow.MeanSum.Stmt) {I : SourceSpace →L[ℝ] ℝ}
    (hI : ∀ u, I u = u.integral) (L : ℕ) :
    ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
      (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
      g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T →
      (∃ ψ ψ' : SourceSpace →L[ℝ] ℝ,
        (∀ u, ψ u = meanFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) u) ∧
        (∀ u, ψ' u = meanFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) u) ∧
        ∀ s, Approx (logs C g) (relErr (2 * (g ^ (49 / 100 : ℝ) * K)) ℓ s) (rate K s) ψ ψ' I I) ∧
      ∀ s, Approx (logs C g) (relErr (2 * (g ^ (49 / 100 : ℝ) * K)) ℓ s) (rate K s)
        (linearHat K (meanBond (1 - (K ^ 2)⁻¹) R T) T 0)
        (linearHat K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) T 0)
        (LocalSpace.coord ℓ 0) (LocalSpace.coord ℓ 0) := by
  obtain ⟨C₁, g₁, hg₁, h1⟩ := hS L
  obtain ⟨N, hN⟩ := exists_constant L C₁ 0 ‖I‖
  refine ⟨3 * N ^ 1 + 1 * N, g₁, hg₁, fun g σ K K' A ℓ R R' T hg hT hTm => ?_⟩
  obtain ⟨hQ3, q1, -, q5, q6, -⟩ := hN g σ K K' A ℓ R R' hT
  have hg01 := hT.range.g_mem
  set Q := logs N g with hQ
  have qfin : 3 * Q ≤ logs (3 * N ^ 1 + 1 * N) g := by
    have := mul_logs_pow_le N 3 1 hg01
    rw [pow_one, ← hQ] at this
    exact_mod_cast this
  have hQ0 : 0 < Q := by linarith
  have hℓ : 1 ≤ ℓ := by have := hT.range.three_le; omega
  have hK := hT.range.length_mem.1
  have hK0 : 0 < K := by linarith
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hg01.1.le _
  have hε1 : ε ≤ 1 := Real.rpow_le_one hg01.1.le hg01.2.le (by norm_num)
  obtain ⟨k1, k2, -, k4⟩ := h1 g σ K K' A ℓ R R' T _ _ hg hT hTm rfl rfl
  have hTT : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨hT.range', hT.range', le_rfl, by linarith [hT.le], hT.free', hT.free'⟩
  obtain ⟨k1', k2', -, k4'⟩ := h1 g σ K' K' A ℓ R' R' T _ _ hg hTT hTm rfl rfl
  obtain ⟨x1, x2, -⟩ := k4 0
  obtain ⟨x1', -⟩ := k4' 0
  -- the relative errors
  have r0 : ∀ s, (K ^ 2)⁻¹ ≤ rate K s := fun s => by
    rw [rate]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [norm_nonneg (latticePoint s)]))
  have d0 : ∀ s, ε ≤ relErr (2 * (ε * K)) ℓ s := fun s => by
    rw [relErr]
    have h2 : 0 ≤ 11 * (ℓ : ℝ) / (1 + ‖latticePoint s‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hK hε0]
  have mk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a a' l : E}, ‖l‖ ≤ 2 * Q →
      ‖a - l‖ ≤ Q * ε → ‖a' - l‖ ≤ Q * ε → ‖a' - a‖ ≤ Q * ε * (K ^ 2)⁻¹ → ∀ s,
      Approx (logs (3 * N ^ 1 + 1 * N) g) (relErr (2 * (ε * K)) ℓ s) (rate K s) a a' l l := by
    intro E _ _ a a' l e1 e2 e3 e4 s
    have hδ := d0 s
    have hρ := r0 s
    have hδ0 := hε0.trans hδ
    have hρ0 := rate_nonneg K s
    have hQε : Q * ε ≤ Q := mul_le_of_le_one_right hQ0.le hε1
    have sz : ∀ {b : E}, ‖b - l‖ ≤ Q * ε → ‖b‖ ≤ 3 * Q := fun {b} hb => by
      have := norm_add_le (b - l) l
      rw [sub_add_cancel] at this
      linarith
    have m1 : Q * ε ≤ 3 * Q * relErr (2 * (ε * K)) ℓ s := by gcongr; linarith
    have m2 : Q * ε * (K ^ 2)⁻¹ ≤ 3 * Q * relErr (2 * (ε * K)) ℓ s * rate K s := by gcongr
    refine Approx.mono (S₁ := 3 * Q) ⟨sz e2, sz e3, by linarith, by linarith, e2.trans m1,
      e3.trans m1, e4.trans ?_, ?_, ?_⟩ qfin hδ0 hρ0
    · calc _ ≤ Q * rate K s := by gcongr
        _ ≤ _ := by gcongr; linarith
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_sub_sub_cancel_right]; exact e4.trans m2
  have op : ∀ {φ : SourceSpace →L[ℝ] ℝ} {B B' : ℝ}, (∀ u, |φ u| ≤ B * ‖u‖) → B ≤ B' → 0 ≤ B' →
      ‖φ‖ ≤ B' := fun h h' h0 =>
    ContinuousLinearMap.opNorm_le_bound _ h0 fun u =>
      (h u).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg u))
  have qε : logs C₁ g * ε ≤ Q * ε := by gcongr
  have qε' : logs C₁ g * ε * (K ^ 2)⁻¹ ≤ Q * ε * (K ^ 2)⁻¹ := by gcongr
  constructor
  · have z1 : ∀ u, |meanFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) u - I u| ≤
        logs C₁ g * ε * ‖u‖ := fun u => by rw [hI]; exact (k2 u).2.1
    have z2 : ∀ u, |meanFunctional K' (meanBond (1 - (K' ^ 2)⁻¹) R' T) u - I u| ≤
        logs C₁ g * ε * ‖u‖ := fun u => by rw [hI]; exact (k2' u).2.1
    obtain ⟨ψ, hψ⟩ := exists_meanFunctional hℓ K _ (fun u => (k1 u).1) z1
    obtain ⟨ψ', hψ'⟩ := exists_meanFunctional hℓ K' _ (fun u => (k1' u).1) z2
    refine ⟨ψ, ψ', hψ, hψ', mk (by linarith) ?_ ?_ ?_⟩
    · refine op (fun u => ?_) qε (by positivity)
      rw [sub_apply, hψ]; exact z1 u
    · refine op (fun u => ?_) qε (by positivity)
      rw [sub_apply, hψ']; exact z2 u
    · refine op (fun u => ?_) qε' (by positivity)
      rw [sub_apply, hψ, hψ']; exact (k2 u).2.2.1
  · refine mk ?_ (x1.trans qε) (x1'.trans qε) (x2.trans qε')
    exact (norm_coord_le (by exact_mod_cast hℓ) 0).trans (by linarith)

end PlanarDrift.CouplingB
