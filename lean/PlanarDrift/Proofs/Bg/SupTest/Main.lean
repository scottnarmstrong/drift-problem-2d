module

public import PlanarDrift.Statements.Bg.Eigenvalue
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Bg.Basic.Laplacian
import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
import PlanarDrift.Proofs.Bg.Hoelder.Mean
import PlanarDrift.Proofs.Bg.Lipschitz.Charts
import PlanarDrift.Proofs.Bg.Lipschitz.LayerNorm

/-! `Bg.SupTest`, §13.3: finitely many test functions control the norm in `L²` of the averages
of `w` over finitely many sets. The averages are the orthogonal projection of `w` on a space of
finite dimension, whose unit ball has a finite net `G_i`; the test functions are close to the
solutions of `-Δψ_i = G_i` by `Bg.TestLaplacian`, which is a hypothesis here. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace SupTest

/-- A finite net of the unit ball of a subspace of finite dimension. -/
theorem exists_net {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Submodule ℝ H)
    [FiniteDimensional ℝ X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (G : Fin N → H), (∀ i, ‖G i‖ ≤ 1) ∧
      ∀ g ∈ X, ‖g‖ ≤ 1 → ∃ i, ‖g - G i‖ ≤ δ := by
  have := FiniteDimensional.proper ℝ X
  obtain ⟨t, ht, htf, hc⟩ := (isCompact_closedBall (0 : X) 1).finite_cover_balls hδ
  obtain ⟨N, f, -, hf⟩ := htf.fin_param
  refine ⟨N, fun i => (f i : H), fun i => ?_, fun g hg h1 => ?_⟩
  · have := ht (hf ▸ mem_range_self i)
    simpa using this
  · have h2 := hc (show (⟨g, hg⟩ : X) ∈ Metric.closedBall 0 1 by simpa using h1)
    simp only [mem_iUnion, exists_prop] at h2
    obtain ⟨x, hx, hx'⟩ := h2
    obtain ⟨i, rfl⟩ := hf ▸ hx
    refine ⟨i, ?_⟩
    have h3 := (Metric.mem_ball.1 hx').le
    rwa [Subtype.dist_eq, dist_eq_norm] at h3

variable {μ : Measure Plane} [IsFiniteMeasure μ] {m : ℕ} {E : Fin m → Set Plane}

/-- The span of the indicator functions, in `L²`. -/
noncomputable def space (μ : Measure Plane) [IsFiniteMeasure μ] (hE : ∀ j, MeasurableSet (E j)) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (range fun j => indicatorConstLp 2 (hE j) (measure_ne_top μ (E j)) (1 : ℝ))

instance (hE : ∀ j, MeasurableSet (E j)) : FiniteDimensional ℝ (space μ hE) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

/-- The averages of `W` are a function `Q` of the span with `‖Q‖² = ⟪W, Q⟫`. -/
theorem exists_average (hE : ∀ j, MeasurableSet (E j)) (h0 : ∀ j, μ (E j) ≠ 0)
    (hd : Pairwise fun j k => Disjoint (E j) (E k)) (W : Lp ℝ 2 μ) :
    ∃ Q ∈ space μ hE, ⟪W, Q⟫ = ‖Q‖ ^ 2 ∧
      Q =ᵐ[μ] fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, W y ∂μ) x := by
  set e : Fin m → Lp ℝ 2 μ :=
    fun j => indicatorConstLp 2 (hE j) (measure_ne_top μ (E j)) (1 : ℝ) with he
  set a : Fin m → ℝ := fun j => ⨍ y in E j, W y ∂μ with ha
  have hW : ∀ j, ⟪W, e j⟫ = μ.real (E j) * a j := fun j => by
    have h1 : μ.real (E j) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 (h0 j)
    rw [real_inner_comm, he, L2.inner_indicatorConstLp_one, ha]
    simp only [setAverage_eq, smul_eq_mul]
    rw [mul_inv_cancel_left₀ h1]
  have hee : ∀ k j, ⟪e k, e j⟫ = if k = j then μ.real (E j) else 0 := fun k j => by
    rw [he, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    split_ifs with h
    · rw [h, inter_self]
    · rw [(hd h).inter_eq, measureReal_empty]
  refine ⟨∑ j, a j • e j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩), ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_right, hW, sum_inner]
    simp [inner_smul_left, hee, mul_comm]
  · have h1 : ∀ j, (a j • e j : Lp ℝ 2 μ) =ᵐ[μ] (E j).indicator fun _ => a j := fun j => by
      filter_upwards [Lp.coeFn_smul (a j) (e j),
        indicatorConstLp_coeFn (p := 2) (hs := hE j) (hμs := measure_ne_top μ (E j)) (c := (1 : ℝ))]
        with x hx hx'
      rw [hx, Pi.smul_apply, he, hx']
      by_cases h : x ∈ E j <;> simp [h]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => a j • e j, ae_all_iff.2 h1]
      with x hx hx'
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hx' j

/-- The norm of `L²(U)` is bounded by `layerNorm`. -/
theorem exists_norm_le {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Plane → ℝ, AEStronglyMeasurable w (volume.restrict U) →
      eLpNorm w 2 (volume.restrict U) ≤ ENNReal.ofReal C * layerNorm U w := by
  obtain ⟨T, hT, h⟩ := Lip.exists_layer_eq hUb
  refine ⟨T ^ (5 / 8 : ℝ), by positivity, fun w hw => ?_⟩
  have h1 := eLpNorm_layer_le hUo hUb hT hw
  rwa [show {x ∈ U | Metric.infDist x Uᶜ < T} = U from h] at h1

/-- The solution of `-Δψ = F` with zero boundary values. -/
theorem exists_solution {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {F : Plane → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    ∃ ψ p, IsH10 U ψ p ∧
      ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x := by
  have hc : IsCoeff U (fun _ => 1) 0 := ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
    1, one_pos, ae_of_all _ fun x => by simp⟩
  obtain ⟨ψ, r, -, hψ, hs, -⟩ := Bg.Dirichlet.proof U (fun _ => 1) 0 0 hUo hUb hc le_rfl 0
    0 IsH1.zero 0 F MemLp.zero hF
  refine ⟨ψ, r, by simpa using hψ, fun φ hφ => ?_⟩
  simpa [flux] using hs φ hφ

/-- The norm of a test function in `L²` of the plane. -/
theorem ofReal_sqrt_test {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ENNReal.ofReal √(∫ x, φ x ^ 2) = eLpNorm φ 2 (volume.restrict U) := by
  have h1 : ∫ x, φ x ^ 2 = ∫ x in U, ‖φ x‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h), zero_pow two_ne_zero]
  rw [h1, ← eLpNorm_two_eq_ofReal_sqrt
    ((hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact).restrict U)]

end SupTest

open SupTest in
/-- `Bg.SupTest`, §13.3, from `Bg.TestLaplacian`. -/
theorem Bg.SupTest.proof_of (hT : Bg.TestLaplacian.Stmt) : Bg.SupTest.Stmt := by
  intro U hU l hl hb M ε m E hε hE hd
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using hU.isBounded.measure_lt_top⟩
  have hEm := fun j => (hE j).1
  have hr : ∀ j, (volume.restrict U).restrict (E j) = volume.restrict (E j) := fun j => by
    rw [Measure.restrict_restrict (hEm j), inter_eq_left.2 (hE j).2.1]
  have hE0 : ∀ j, volume.restrict U (E j) ≠ 0 := fun j => by
    rw [Measure.restrict_apply (hEm j), inter_eq_left.2 (hE j).2.1]
    exact (hE j).2.2
  obtain ⟨C, hC, hn⟩ := exists_norm_le hU.isOpen hU.isBounded
  set B := C * |M| with hB
  have hB0 : 0 ≤ B := by positivity
  set δ := ε / (B + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδB : δ * B + δ = ε := by rw [hδ]; field_simp
  have hδε : δ ≤ ε := by linarith [mul_nonneg hδ0.le hB0]
  obtain ⟨N, G, hG, hnet⟩ := exists_net (space (volume.restrict U) hEm) hδ0
  have key : ∀ i, ∃ φ, IsTest U φ ∧ √(∫ x, φ x ^ 2) ≤ l⁻¹ + ε ∧
      ∀ w : Plane → ℝ, MemLp w 2 (volume.restrict U) → layerNorm U w ≤ ENNReal.ofReal M →
        |∫ x in U, w x * (G i x + Δ φ x)| ≤ δ := fun i => by
    obtain ⟨ψ, p, hψ, hs⟩ := exists_solution hU.isOpen hU.isBounded (Lp.memLp (G i))
    obtain ⟨φ, hφ, h1, h2⟩ := hT U hU _ ψ p (Lp.memLp (G i)) hψ hs M δ hδ0
    refine ⟨φ, hφ, ?_, h2⟩
    have h3 : eLpNorm ψ 2 (volume.restrict U) ≤ ENNReal.ofReal l⁻¹ := by
      have h4 := hb _ ψ p (Lp.memLp (G i)) hψ hs
      rw [← Lp.enorm_def, ← ofReal_norm] at h4
      have h5 := h4.trans (ENNReal.ofReal_le_ofReal (hG i))
      rw [ENNReal.ofReal_one, mul_comm] at h5
      rw [ENNReal.ofReal_inv_of_pos hl]
      exact ENNReal.le_inv_iff_mul_le.2 h5
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_sqrt_test hφ, ENNReal.ofReal_add (by positivity) hε.le, add_comm]
    have h6 : MemLp φ 2 (volume.restrict U) :=
      (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact).restrict U
    calc eLpNorm φ 2 (volume.restrict U)
        = eLpNorm ((fun x => φ x - ψ x) + ψ) 2 (volume.restrict U) := by congr 1; ext x; simp
      _ ≤ _ := eLpNorm_add_le one_le_two
      _ ≤ _ := add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hδε)) h3
  choose φ hφ hφn hφw using key
  refine ⟨N, φ, fun i => ⟨hφ i, hφn i⟩, fun w hw hwM => ?_⟩
  set W := hw.toLp w with hWdef
  have hWw : W =ᵐ[volume.restrict U] w := hw.coeFn_toLp
  have hWB : ‖W‖ ≤ B := by
    rw [hWdef, Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hB0 ((hn w hw.aestronglyMeasurable).trans ?_)
    rw [hB, ENNReal.ofReal_mul hC]
    gcongr
    exact hwM.trans (ENNReal.ofReal_le_ofReal (le_abs_self M))
  obtain ⟨Q, hQX, hQ, hQe⟩ := exists_average hEm hE0 hd W
  have hQ1 : ‖‖Q‖⁻¹ • Q‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨i, hi⟩ := hnet _ (Submodule.smul_mem _ ‖Q‖⁻¹ hQX) hQ1
  refine ⟨i, ?_⟩
  have e1 : ⟪W, ‖Q‖⁻¹ • Q⟫ = ‖Q‖ := by
    rw [inner_smul_right, hQ]
    by_cases h : ‖Q‖ = 0
    · simp [h]
    · field_simp
  have e2 : ⟪W, G i⟫ = ∫ x in U, w x * G i x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hWw] with x hx
    simp [hx, mul_comm]
  have hL : MemLp (Δ (φ i)) 2 (volume.restrict U) := by
    have hs : HasCompactSupport (Δ (φ i)) := by
      refine HasCompactSupport.of_support_subset_isCompact (hφ i).compact fun x hx => ?_
      by_contra h
      have h0 : φ i =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
      exact hx (by rw [(InnerProductSpace.laplacian_congr_nhds h0).self_of_nhds]; simp)
    exact ((Basic.continuous_laplacian (hφ i).contDiff).memLp_of_hasCompactSupport hs).restrict U
  have e3 : ∫ x in U, w x * (G i x + Δ (φ i) x) =
      (∫ x in U, w x * G i x) + ∫ x in U, w x * Δ (φ i) x := by
    simp only [mul_add]
    exact integral_add (hw.integrable_mul (Lp.memLp (G i))) (hw.integrable_mul hL)
  have h1 := hφw i w hw hwM
  rw [e3, ← e2] at h1
  have h2 : ⟪W, ‖Q‖⁻¹ • Q - G i⟫ ≤ B * δ :=
    (real_inner_le_norm _ _).trans (mul_le_mul hWB hi (norm_nonneg _) hB0)
  rw [inner_sub_right, e1] at h2
  have h3 : ‖Q‖ ≤ |∫ x in U, w x * Δ (φ i) x| + ε := by
    have := abs_le.1 h1
    linarith [neg_abs_le (∫ x in U, w x * Δ (φ i) x)]
  have h4 : eLpNorm (fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, w y) x) 2
      (volume.restrict U) = ENNReal.ofReal ‖Q‖ := by
    rw [ofReal_norm, Lp.enorm_def]
    refine eLpNorm_congr_ae (hQe.trans (ae_of_all _ fun x => ?_)).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext
    rw [← hr j]
    exact average_congr (ae_restrict_of_ae hWw)
  rw [h4]
  exact ENNReal.ofReal_le_ofReal h3

end PlanarDrift
