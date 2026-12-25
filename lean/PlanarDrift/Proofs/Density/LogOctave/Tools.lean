module

public import PlanarDrift.Proofs.Density.Octave.Ring
public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Elliptic.Harmonic.Tools
public import PlanarDrift.Proofs.Bg.Basic.Disk
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for Lemma 9.1, §9.1: the duality of the norms of order `±1/10` for
integrals over a square, the norm of a bounded Lipschitz function, translated bumps as test
functions in a square, the integration by parts against a gradient, and the passage from the ratio
to its logarithm. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.LogOctave

section pairing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The duality of the two norms, for an integral. -/
lemma abs_integral_inner_le {z : Plane} {l N P : ℝ} (hl : 0 < l) (hN : 0 ≤ N) (hP : 0 ≤ P)
    {G Ψ : Plane → E} (hG : ENNReal.ofReal l * negNorm (1 / 10) z l G ≤ ENNReal.ofReal N)
    (hΨ : posNorm (1 / 10) z l Ψ ≤ ENNReal.ofReal P) :
    |∫ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ l * (N * P) := by
  have h1 := DualAux.abs_pairing_le hl (1 / 10) (G := G)
    (hΨ.trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : ENNReal.ofReal (l * |⨍ x in openSquare z l, ⟪G x, Ψ x⟫|) ≤
      ENNReal.ofReal (N * P) := by
    rw [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hN]
    calc _ ≤ ENNReal.ofReal l * (negNorm (1 / 10) z l G * posNorm (1 / 10) z l Ψ) := by gcongr
      _ = ENNReal.ofReal l * negNorm (1 / 10) z l G * posNorm (1 / 10) z l Ψ := by ring
      _ ≤ _ := by gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [setAverage_eq, Hoelder.volume_real_openSquare z hl.le, smul_eq_mul, abs_mul,
    abs_of_pos (by positivity)] at h2
  calc _ = l * (l * ((l ^ 2)⁻¹ * |∫ x in openSquare z l, ⟪G x, Ψ x⟫|)) := by field_simp
    _ ≤ _ := by gcongr

/-- The norm of order `1/10` of a bounded Lipschitz continuous function. -/
lemma exists_posNorm_scalar : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l a Λ : ℝ)
    (f : Plane → ℝ), 0 < l → 0 ≤ a → 0 ≤ Λ → (∀ x, |f x| ≤ a) →
    (∀ x y, |f x - f y| ≤ Λ * ‖x - y‖) →
    posNorm (1 / 10) z l f ≤ ENNReal.ofReal (C * (a + l * Λ)) := by
  obtain ⟨C, hC, h⟩ := TK.PosOfDecay.proof (1 / 10) 1 (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC, fun z l a Λ Ψ hl ha hΛ h0 h1 => ((h ℝ z l hl Ψ).2).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hl.le]
  refine mul_le_mul_right (add_le_add (iSup₂_le fun x hx => ?_) ?_) _
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h0 x)
  · rw [Real.rpow_one]
    refine mul_le_mul_right (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) _
    rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hΛ]
    exact ENNReal.ofReal_le_ofReal (h1 x y)

end pairing

/-- An integral over a square of a function which is bounded there. -/
lemma abs_setIntegral_le {z : Plane} {l M : ℝ} (hl : 0 ≤ l) {f : Plane → ℝ}
    (hf : ∀ x ∈ openSquare z l, |f x| ≤ M) : |∫ x in openSquare z l, f x| ≤ M * l ^ 2 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (C := M)
    (Spaces.isBounded_openSquare z l).measure_lt_top fun x hx => hf x hx
  rwa [Hoelder.volume_real_openSquare z hl] at h

/-- A translated bump is a test function in every set which contains its disk. -/
lemma isTest_shift {f : Plane → ℝ} {R : ℝ} {A : ℕ → ℝ} (h : DensOctave.Bump f R A) {a : Plane}
    {U : Set Plane} (hU : closedBall a R ⊆ U) : IsTest U fun y => f (y - a) := by
  refine ⟨(h.isTest_comp_sub a).contDiff, (h.isTest_comp_sub a).compact, ?_⟩
  refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans hU
  rw [mem_closedBall, dist_eq_norm]
  by_contra hn
  exact hy (h.zero_of _ (not_le.1 hn))

lemma closedBall_subset_square {a z : Plane} {t l : ℝ} (h : ‖a - z‖ + t < l / 2) :
    closedBall a t ⊆ openSquare z l := fun x hx i => by
  rw [mem_closedBall, dist_eq_norm] at hx
  have h1 : |(x - z) i| ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) i
  have h2 := norm_add_le (x - a) (a - z)
  rw [sub_add_sub_cancel] at h2
  rw [PiLp.sub_apply] at h1
  linarith

/-- `∫ p·∇φ = -∫ ζ Δφ` for a test function `φ` and `ζ ∈ H¹` with the gradient `p`. -/
lemma integral_inner_gradient {U : Set Plane} {ζ φ : Plane → ℝ} {p : Plane → Plane}
    (hζ : IsH1 U ζ p) (hφ : IsTest U φ) :
    ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, ζ x * -divergence (∇ φ) x := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (∇ φ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp
      (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have e (i : Fin 2) : (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) = fun x => ∇ φ x i :=
    funext fun x => (Spaces.gradient_apply φ x i).symm
  have ht (i : Fin 2) : IsTest U fun x => ∇ φ x i :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc,
      e i ▸ hφ.hasCompactSupport_fderiv_apply _,
      e i ▸ (tsupport_fderiv_apply_subset ℝ _).trans hφ.support⟩
  have hd (i : Fin 2) (x : Plane) :
      fderiv ℝ (fun x => ∇ φ x i) x (EuclideanSpace.single i 1) =
        fderiv ℝ (∇ φ) x (EuclideanSpace.single i 1) i := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hc.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => ∇ φ x i) x = _ at h
    rw [h]; rfl
  have key (i : Fin 2) := hζ.weakGrad _ (ht i) i
  simp only [hd] at key
  have i1 (i : Fin 2) : Integrable (fun x => p x i * ∇ φ x i) (volume.restrict U) :=
    (Spaces.memLp_apply hζ.gradMemLp i).integrable_mul ((ht i).memLp 2 _)
  have i2 (i : Fin 2) : Integrable (fun x => ζ x *
      fderiv ℝ (∇ φ) x (EuclideanSpace.single i 1) i) (volume.restrict U) := by
    have := (ht i).memLp_fderiv_apply (EuclideanSpace.single i 1) 2 (volume.restrict U)
    simp only [hd] at this
    exact hζ.memLp.integrable_mul this
  calc _ = ∫ x in U, (p x 0 * ∇ φ x 0 + p x 1 * ∇ φ x 1) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        ring
    _ = -((∫ x in U, ζ x * fderiv ℝ (∇ φ) x (EuclideanSpace.single 0 1) 0) +
          ∫ x in U, ζ x * fderiv ℝ (∇ φ) x (EuclideanSpace.single 1 1) 1) := by
        rw [integral_add (i1 0) (i1 1), key, key]; ring
    _ = _ := by
        rw [← integral_add (i2 0) (i2 1), ← integral_neg]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [divergence]
        ring

/-- The last step, §9.1: from the ratio to its logarithm. -/
lemma abs_log_ratio_le {A B r₁ r₂ Z d ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hd : 14 * d ≤ 1) (hεκ : ε + κ ≤ 1 / 4) (hZ : |Z| ≤ d) (hAB : |A - B - Z| ≤ d * ε)
    (hB : |B - 1| ≤ ε) (h₁ : |r₁| ≤ d * κ) (h₂ : |r₂| ≤ d * κ) :
    |Real.log ((A + r₁) / (B + r₂)) - Z| ≤ 6 * d * (ε + κ) + 98 * d ^ 2 := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hZ
  have hdκ : d * κ ≤ κ := mul_le_of_le_one_left hκ (by linarith only [hd])
  set D := B + r₂ with hD
  have hD1 : |1 - D| ≤ ε + κ := by
    have : 1 - D = -(B - 1) - r₂ := by rw [hD]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith
  have hD2 : 1 / 2 ≤ D := by linarith [(abs_le.1 hD1).2]
  have hD0 : 0 < D := by linarith
  set q := (A + r₁) / D - 1 with hq
  have e1 : q - Z = (A - B - Z + (r₁ - r₂) + Z * (1 - D)) / D := by
    rw [hq, hD]; rw [hD] at hD0; field_simp; ring
  have h3 : |q - Z| ≤ 6 * d * (ε + κ) := by
    rw [e1, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have a1 : |A - B - Z + (r₁ - r₂) + Z * (1 - D)| ≤ d * ε + 2 * (d * κ) + d * (ε + κ) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hAB ?_)) ?_)
      · exact (abs_sub _ _).trans (by linarith)
      · rw [abs_mul]; gcongr
    have a2 : 6 * d * (ε + κ) * (1 / 2) ≤ 6 * d * (ε + κ) * D := by gcongr
    exact a1.trans (le_trans (by linarith only [mul_nonneg hd0 hε]) a2)
  have h4 : |q| ≤ 7 * d := by
    have a1 : |q| ≤ |q - Z| + |Z| := by simpa using abs_add_le (q - Z) Z
    have a2 : 6 * d * (ε + κ) ≤ 6 * d * (1 / 4) :=
      mul_le_mul_of_nonneg_left hεκ (mul_nonneg (by norm_num) hd0)
    linarith only [a1, a2, h3, hZ, hd0]
  have h5 : |Real.log (1 + q) - q| ≤ 98 * d ^ 2 := by
    have h6 : |q| ≤ 1 / 2 := by linarith
    have h7 := (abs_le.1 h6).1
    have h8 : 0 < 1 + q := by linarith
    have h9 := Real.log_le_sub_one_of_pos h8
    have h10 := Real.one_sub_inv_le_log_of_pos h8
    have h11 : q - 2 * q ^ 2 ≤ 1 - (1 + q)⁻¹ := by
      rw [show 1 - (1 + q)⁻¹ = q / (1 + q) by field_simp; ring, le_div_iff₀ h8]
      linarith only [mul_nonneg (sq_nonneg q) (by linarith only [h7] : 0 ≤ 1 + 2 * q)]
    have h12 : q ^ 2 ≤ (7 * d) ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    rw [abs_le]
    exact ⟨by linarith only [h10, h11, h12], by linarith only [h9, sq_nonneg d]⟩
  have e2 : (A + r₁) / D = 1 + q := by rw [hq]; ring
  rw [e2]
  calc _ = |(Real.log (1 + q) - q) + (q - Z)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end PlanarDrift.LogOctave
