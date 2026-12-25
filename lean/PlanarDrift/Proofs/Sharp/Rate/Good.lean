module

public import PlanarDrift.Proofs.Bg.Lipschitz.LayerNorm
public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Proofs.Good.DirichletLarge
public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Statements.Good.DirichletLarge
public import PlanarDrift.Statements.Good.DirichletUnit
public import PlanarDrift.Statements.Good.Gauge
public import PlanarDrift.Statements.Good.Squares

/-! Assembly of `Good.DirichletWeighted` and `Good.DirichletCompact`, §4.3, §13.3: from
good squares to the gauged square of side one, and the compactness from the bound near the boundary
and the interior regularity. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- Two solutions of the problems of Proposition 4.6 in a gauged square, in units of its side. -/
theorem exists_dirichletPair (hDi : Good.Dilate.Stmt) (hG : Good.GaugePrimal.Stmt) {U : Set Plane}
    (hUo : IsOpen U) (hU1 : U ⊆ openSquare 0 1) {η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ}
    {e : Plane → Plane} {σ r δ : ℝ} {z : Plane} {l : ℝ} (hg : IsGaugedSquare η b ρ k e σ r δ z l)
    {f h u v : Plane → ℝ} {p ph : Plane → Plane} {H : Fin 2 → Plane → Plane} (hf : IsH1 U f p)
    (hh : IsH2 U h ph H) (hu : SolvesDirichlet U 1 (fun x => (η * l) • b (z + l • x)) f h u)
    (hv : SolvesDirichlet U σ 0 f h v) :
    ∃ (η' : ℝ) (b' : Plane → Plane) (ρ' k' : Plane → ℝ) (e' : Plane → Plane) (r' : ℝ)
      (pu pv : Plane → Plane), IsGaugedSquare η' b' ρ' k' e' σ r' δ 0 1 ∧
        IsDirichletPair U ρ' k' e' σ f h u v p ph pu pv H := by
  have hl := hg.side_pos
  have hg' := hDi η b ρ k e σ r δ z l z l hl hg
  rw [sub_self, smul_zero, div_self hl.ne'] at hg'
  obtain ⟨pu, pw, hu1, hu2, hu3⟩ := hu
  obtain ⟨pv, pz, hv1, hv2, hv3⟩ := hv
  refine ⟨_, _, _, _, _, _, pu, pv, hg', hf, hh, hu1, ⟨pw, hu2⟩, ?_, hv1, ⟨pz, hv2⟩, ?_⟩
  · refine (hG U (l * η) (rescale z l b) _ _ _ (r / l) hUo hg'.measurable hg'.norm_le hg'.length_pos
      (hg'.gauge.mono hUo hU1) u f pu (fun y t ht => IsH1.mono (Spaces.isOpen_openSquare y t)
        (subset_closure.trans ht) hu1) hf.memLp).1 fun φ hφ => ?_
    have hm : AEStronglyMeasurable (rescale z l b) (volume.restrict U) :=
      hg'.measurable.aestronglyMeasurable
    have m0 : MemLp (fun x => ⟪rescale z l b x, pu x⟫) 2 (volume.restrict U) :=
      hu1.gradMemLp.of_le (hm.inner hu1.gradMemLp.aestronglyMeasurable)
        (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hg'.norm_le x)))
    have m1 : MemLp (fun x => l * η * ⟪rescale z l b x, pu x⟫) 2 (volume.restrict U) :=
      m0.const_mul _
    have e1 := hu3 φ hφ
    rw [one_mul, ← integral_add (integrable_inner_test hu1.gradMemLp hφ) ?_] at e1
    · rw [← e1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [rescale, real_inner_smul_left, zero_mul, add_zero, mul_comm η l]
    · refine (integrable_mul_test m1 hφ).congr (ae_of_all _ fun x => ?_)
      simp only [rescale, real_inner_smul_left, mul_comm η l]
  · intro φ hφ
    have e1 := hv3 φ hφ
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, add_zero, sub_zero] at e1 ⊢
    rw [← e1, ← integral_const_mul]
    simp [flux]

/-- The same for a good square with centre `0` and side `S ≥ r`; `C` is universal. -/
theorem exists_dirichletPair_good (hO : Good.OfGood.Stmt) (hDi : Good.Dilate.Stmt)
    (hG : Good.GaugePrimal.Stmt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set Plane, IsOpen U →
      U ⊆ openSquare 0 1 → ∀ (μ : Measure Drift) (η r S δ : ℝ) (b : Drift), 0 < η → 1 ≤ r → r ≤ S →
      runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ 1 → IsGoodAt μ η r δ 0 S b →
      ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * S) • b (S • x)) f h u →
      SolvesDirichlet U (runningDiffusivity μ η r) 0 f h v →
      ∃ (η' : ℝ) (b' : Plane → Plane) (ρ' k' : Plane → ℝ) (e' : Plane → Plane) (r' : ℝ)
        (pu pv : Plane → Plane),
        IsGaugedSquare η' b' ρ' k' e' (runningDiffusivity μ η r) r' (C * δ) 0 1 ∧
        IsDirichletPair U ρ' k' e' (runningDiffusivity μ η r) f h u v p ph pu pv H := by
  obtain ⟨C, hC, hO⟩ := hO
  refine ⟨C, hC, fun U hUo hU1 μ η r S δ b hη hr hS hσ hδ hδ1 hg f h u v p ph H hf hh hu hv => ?_⟩
  exact exists_dirichletPair hDi hG hUo hU1 (hO η _ r δ b 0 S
    (IsGoodAt.isGoodSquare hg hη (by linarith) hS hσ ⟨hδ, hδ1⟩)) hf hh
    (by simpa only [zero_add] using hu) hv

theorem Good.DirichletWeighted.proof_of (hO : Good.OfGood.Stmt) (hDi : Good.Dilate.Stmt)
    (hG : Good.GaugePrimal.Stmt) (hW : Good.WeightedUnit.Stmt) : Good.DirichletWeighted.Stmt := by
  intro U hU hU1
  obtain ⟨C₁, hC₁, hP⟩ := exists_dirichletPair_good hO hDi hG
  obtain ⟨δ₀, C, hδ₀, hC, hW⟩ := hW U hU hU1
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨min (δ₀ / C₁) 1, C * C₁, by positivity, by positivity,
    fun μ η r S δ b hη hr hS hσ hδ hδ' hg f h u v p ph H hf hh hu hv => ?_⟩
  obtain ⟨η', b', ρ', k', e', r', pu, pv, h1, h2⟩ := hP U hU.isOpen hU1 μ η r S δ b hη hr hS hσ hδ
    (hδ'.trans (min_le_right _ _)) hg f h u v p ph H hf hh hu hv
  have h3 : δ * C₁ ≤ δ₀ := (le_div_iff₀ hC₁').1 (hδ'.trans (min_le_left _ _))
  have := hW _ _ _ _ _ _ _ _ h1 (by linarith) _ _ _ _ _ _ _ _ _ h2
  rwa [← mul_assoc] at this

theorem Good.DirichletCompact.proof_of (hO : Good.OfGood.Stmt) (hDi : Good.Dilate.Stmt)
    (hG : Good.GaugePrimal.Stmt) (hW : Good.WeightedUnit.Stmt) (hI : Good.InteriorUnit.Stmt)
    (hC : Bg.CellCover.Stmt) : Good.DirichletCompact.Stmt := by
  intro U hU hU1
  obtain ⟨C₁, hC₁, hP⟩ := exists_dirichletPair_good hO hDi hG
  obtain ⟨δ₁, CW, hδ₁, hCW, hW⟩ := hW U hU hU1
  obtain ⟨δ₂, hδ₂, hI⟩ := hI U hU hU1
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨min (min δ₁ δ₂ / C₁) 1, by positivity, fun ε hε => ?_⟩
  -- the width of the layer
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ^ (5 / 8 : ℝ) * (CW * C₁) ≤ ε / 2 := by
    refine ⟨(ε / 2 / (CW * C₁)) ^ (8 / 5 : ℝ), by positivity, ?_⟩
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨ℓ, M, hℓ, hM, hC⟩ := hC U hU.isOpen hU1 t ht
  obtain ⟨CI, hCI, hI⟩ := hI ℓ hℓ
  -- the generation
  obtain ⟨i, hi⟩ : ∃ i : ℕ, M * (CI * C₁ * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ)) ≤ ε / 2 := by
    have h1 : Tendsto (fun i : ℕ => M * (CI * C₁ * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun i : ℕ => ((3 : ℝ) ^ (-(9 / 10) : ℝ)) ^ i) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
      have h3 := (h2.const_mul (CI * C₁)).const_mul M
      simp only [mul_zero] at h3
      refine h3.congr fun i => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
    exact ((h1.eventually_lt_const (half_pos hε)).exists).imp fun _ h => h.le
  obtain ⟨m, E, hE, hEd, hC⟩ := hC i
  refine ⟨m, E, hE, hEd, fun μ η r S δ b hη hr hS hσ hδ hδ' hg f h u v p ph H hf hh hu hv => ?_⟩
  obtain ⟨η', b', ρ', k', e', r', pu, pv, h1, h2⟩ := hP U hU.isOpen hU1 μ η r S δ b hη hr hS hσ hδ
    (hδ'.trans (min_le_right _ _)) hg f h u v p ph H hf hh hu hv
  have h3 : C₁ * δ ≤ min δ₁ δ₂ := by
    rw [mul_comm]; exact (le_div_iff₀ hC₁').1 (hδ'.trans (min_le_left _ _))
  have a1 := hW _ _ _ _ _ _ _ _ h1 (h3.trans (min_le_left _ _)) _ _ _ _ _ _ _ _ _ h2
  have a2 := hI _ _ _ _ _ _ _ _ h1 (h3.trans (min_le_right _ _)) _ _ _ _ _ _ _ _ _ h2
  have hwm : MemLp (fun x => u x - v x) 2 (volume.restrict U) := h2.isH1.memLp.sub h2.isH1_hom.memLp
  refine (hC _ _ hwm fun y hy => a2 y hy i).trans ?_
  have a3 := (eLpNorm_layer_le hU.isOpen hU.isBounded ht hwm.aestronglyMeasurable).trans
    (mul_le_mul_right a1 _)
  refine (add_le_add a3 le_rfl).trans ?_
  rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal M), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hM, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have b1 := mul_le_mul_of_nonneg_right htε hδ.le
  have b2 := mul_le_mul_of_nonneg_right hi hδ.le
  linarith

end PlanarDrift
