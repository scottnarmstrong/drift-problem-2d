module

public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Statements.Sharp.Iterated

/-! `Sharp.Blocks`, §13.2: for large lengths the parts of `S_r'` in the blocks are bounded
by `g^{.55}`, centered and independent.

Hypotheses: `Residual.LocalField` (measurability and the bound `C δ B` of the local integrals) and
`Sharp.Numbers` (the sizes of the parameters). -/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace

namespace PlanarDrift.Blocks

variable {S : Scales}

/-- The points of the plane which matter for the inner part of a block. -/
@[expose] def innerSet (S : Scales) (k : Fin 2 → ℤ) : Set Plane :=
  ⋃ z ∈ S.innerBlock k, S.haloAt z

lemma isOpen_innerSet (k : Fin 2 → ℤ) : IsOpen (innerSet S k) :=
  isOpen_biUnion fun z _ => LeadingB.isOpen_haloAt z

lemma mem_innerBlock {z k : Fin 2 → ℤ} : z ∈ S.innerBlock k ↔
    ∀ i, (S.n : ℤ) * k i + S.N ≤ z i ∧ z i < S.n * k i + S.n - S.N := by
  simp only [Scales.innerBlock, Fintype.mem_piFinset, Finset.mem_Ico]

lemma card_innerBlock_le (k : Fin 2 → ℤ) : ((S.innerBlock k).card : ℝ) ≤ (S.n : ℝ) ^ 2 := by
  have h (i : Fin 2) :
      (Finset.Ico ((S.n : ℤ) * k i + S.N) (S.n * k i + S.n - S.N)).card ≤ S.n := by
    rw [Int.card_Ico]; omega
  have : (S.innerBlock k).card ≤ S.n ^ 2 := by
    rw [Scales.innerBlock, Fintype.card_piFinset, Fin.prod_univ_two, sq]
    exact Nat.mul_le_mul (h 0) (h 1)
  exact_mod_cast this

/-- The halos of the inner parts of two blocks are far apart, because of the corridors. -/
lemma one_le_dist_innerSet (hr : 1 ≤ S.r₀) {k k' : Fin 2 → ℤ} (hne : k ≠ k') {y y' : Plane}
    (hy : y ∈ innerSet S k) (hy' : y' ∈ innerSet S k') : 1 ≤ dist y y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  simp only [innerSet, mem_iUnion] at hy hy'
  obtain ⟨z, hz, hy⟩ := hy
  obtain ⟨z', hz', hy'⟩ := hy'
  have h1 := mem_innerBlock.1 hz i
  have h2 := mem_innerBlock.1 hz' i
  have a1 := hy i
  have a2 := hy' i
  simp only [PiLp.smul_apply, latticePoint, smul_eq_mul] at a1 a2
  have hgap : 2 * (S.N : ℤ) + 1 ≤ |z i - z' i| := by
    have hn0 : (0 : ℤ) ≤ S.n := Int.natCast_nonneg _
    rcases lt_or_gt_of_ne hi with h | h
    · have h3 : k i + 1 ≤ k' i := by omega
      have h4 : (S.n : ℤ) * (k i + 1) ≤ S.n * k' i := mul_le_mul_of_nonneg_left h3 hn0
      rw [abs_sub_comm]
      exact le_trans (by linarith [h1.2, h2.1]) (le_abs_self _)
    · have h3 : k' i + 1 ≤ k i := by omega
      have h4 : (S.n : ℤ) * (k' i + 1) ≤ S.n * k i := mul_le_mul_of_nonneg_left h3 hn0
      exact le_trans (by linarith [h1.1, h2.2]) (le_abs_self _)
  have hgap' : 2 * (S.N : ℝ) + 1 ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hgap
  have hr0 : 0 < S.r₀ := by linarith
  have h5 : S.r₀ * |(z i : ℝ) - z' i| ≤ |y i - y' i| + S.N * S.r₀ := by
    rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]
    have e : S.r₀ * ((z i : ℝ) - z' i) =
        (y i - y' i) - (y i - S.r₀ * z i) + (y' i - S.r₀ * z' i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (y i - y' i) (y i - S.r₀ * z i)
    linarith
  have h6 : |y i - y' i| ≤ dist y y' := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (y - y') i
  have h7 : S.r₀ * (2 * (S.N : ℝ) + 1) ≤ S.r₀ * |(z i : ℝ) - z' i| :=
    mul_le_mul_of_nonneg_left hgap' hr0.le
  have h8 : 0 ≤ (S.N : ℝ) * S.r₀ := by positivity
  linarith

/-- The test field `ω_z p` of the cell `z`. -/
lemma isCkTest_unit {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {K : ℝ}
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K) (z : Fin 2 → ℤ) :
    IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (K * 1))
      (fun y => ω (y - latticePoint z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  refine LeadingB.isCkTest_cell hω hK (f := fun _ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    contDiff_const z zero_le_one fun y _ i _ => ?_
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h.ne']
    simp

/-- The four properties for one length. -/
lemma blockPart_facts {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {K : ℝ}
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K) (hK1 : 1 ≤ K) {C : ℝ} (hC : 0 < C)
    (F : LeadingB.LocalFacts S C) (hμ : IsDriftLaw S.μ S.Q) (hr : 1 ≤ S.r₀)
    (hg : 0 < S.g) (hg1 : S.g ≤ 1) (hh0 : 0 ≤ S.h) (hh : S.h ≤ S.g ^ (1 / 10 : ℝ))
    {φ : Plane → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (hδ : 32 * C * K * M * S.δ ≤ S.g ^ (1 / 2 - 1 / 100 : ℝ)) :
    (∀ k, Measurable (S.blockPart ω φ k)) ∧
      (∀ k b, |S.blockPart ω φ k b| ≤ S.g ^ (11 / 20 : ℝ)) ∧
      (∀ k, ∫ b, S.blockPart ω φ k b ∂S.μ = 0) ∧
      iIndepFun (fun k => S.blockPart ω φ k) S.μ := by
  have := S.isProbabilityMeasure
  set p : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hδ0 := F.delta
  have hsig (z : Fin 2 → ℤ) : Measurable[Drift.sigma (S.haloAt z)] (S.localCell ω p z) :=
    F.sigmaMeas z _ _ (isCkTest_unit hω hK z)
  have hmeas (z : Fin 2 → ℤ) : Measurable (S.localCell ω p z) :=
    (hsig z).mono (Drift.sigma_le (LeadingB.isOpen_haloAt z).measurableSet) le_rfl
  have hle (z : Fin 2 → ℤ) (b : Drift) : |S.localCell ω p z b| ≤ C * S.δ * (4 * (K * 1)) :=
    F.le z _ _ (isCkTest_unit hω hK z) b
  have hint (z : Fin 2 → ℤ) : Integrable (S.localCell ω p z) S.μ :=
    .of_bound (hmeas z).aestronglyMeasurable _ (.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hle z b)
  have hcm (z : Fin 2 → ℤ) : Measurable (S.centeredCell ω z) :=
    (hmeas z).sub_const _
  have hci (z : Fin 2 → ℤ) : Integrable (S.centeredCell ω z) S.μ :=
    (hint z).sub (integrable_const _)
  have hc0 (z : Fin 2 → ℤ) : ∫ b, S.centeredCell ω z b ∂S.μ = 0 := by
    change ∫ b, (S.localCell ω p z b - ∫ d, S.localCell ω p z d ∂S.μ) ∂S.μ = 0
    rw [integral_sub (hint z) (integrable_const _), integral_const]
    simp
  have hcb (z : Fin 2 → ℤ) (b : Drift) :
      |S.centeredCell ω z b| ≤ 2 * (C * S.δ * (4 * (K * 1))) := by
    change |S.localCell ω p z b - ∫ d, S.localCell ω p z d ∂S.μ| ≤ _
    have h2 : |∫ d, S.localCell ω p z d ∂S.μ| ≤ C * S.δ * (4 * (K * 1)) := by
      have := norm_integral_le_of_norm_le_const (μ := S.μ) (f := S.localCell ω p z)
        (C := C * S.δ * (4 * (K * 1)))
        (.of_forall fun d => by rw [Real.norm_eq_abs]; exact hle z d)
      simpa using this
    refine (abs_sub _ _).trans ?_
    linarith [hle z b]
  refine ⟨fun k => ?_, fun k b => ?_, fun k => ?_, ?_⟩
  · exact (Finset.measurable_sum _ fun z _ => (hcm z).const_mul _).const_mul _
  · have hn : (S.n : ℝ) ≤ 2 * S.g ^ (-(1 / 100) : ℝ) := by
      have h1 : 1 ≤ S.g ^ (-(1 / 100) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
      have h2 : (S.n : ℝ) < S.g ^ (-(1 / 100) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    set B : ℝ := M * (2 * (C * S.δ * (4 * (K * 1)))) with hB
    have hB0 : 0 ≤ B := by
      have : 0 ≤ K := by linarith
      positivity
    have hsum : |∑ z ∈ S.innerBlock k, φ (S.h • latticePoint z) * S.centeredCell ω z b| ≤
        (S.n : ℝ) ^ 2 * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ B fun z _ => ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul (hM _) (hcb z b) (abs_nonneg _) hM0
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_innerBlock_le k) hB0
    have hn2 : (S.n : ℝ) ^ 2 ≤ (2 * S.g ^ (-(1 / 100) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn 2
    calc |S.blockPart ω φ k b|
        = S.h * |∑ z ∈ S.innerBlock k, φ (S.h • latticePoint z) * S.centeredCell ω z b| := by
          rw [Scales.blockPart, abs_mul, abs_of_nonneg hh0]
      _ ≤ S.g ^ (1 / 10 : ℝ) * ((2 * S.g ^ (-(1 / 100) : ℝ)) ^ 2 * B) :=
          mul_le_mul hh (hsum.trans (mul_le_mul_of_nonneg_right hn2 hB0)) (abs_nonneg _)
            (by positivity)
      _ = S.g ^ (1 / 10 : ℝ) * (S.g ^ (-(1 / 100) : ℝ)) ^ 2 * (32 * C * K * M * S.δ) := by
          rw [hB]; ring
      _ ≤ S.g ^ (1 / 10 : ℝ) * (S.g ^ (-(1 / 100) : ℝ)) ^ 2 *
            S.g ^ (1 / 2 - 1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = S.g ^ (57 / 100 : ℝ) := by
          rw [sq, ← Real.rpow_add hg, ← Real.rpow_add hg, ← Real.rpow_add hg]
          norm_num
      _ ≤ S.g ^ (11 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  · change ∫ b, S.h * ∑ z ∈ S.innerBlock k,
      φ (S.h • latticePoint z) * S.centeredCell ω z b ∂S.μ = 0
    rw [integral_const_mul, integral_finsetSum _ fun z _ => (hci z).const_mul _]
    simp only [integral_const_mul, hc0, mul_zero, Finset.sum_const_zero]
  · have hX (k : Fin 2 → ℤ) : Measurable[Drift.sigma (innerSet S k)] (S.blockPart ω φ k) := by
      refine (Finset.measurable_sum _ fun z hz => ?_).const_mul _
      refine (((hsig z).mono (Drift.sigma_mono (LeadingB.isOpen_haloAt z).measurableSet
        (isOpen_innerSet k).measurableSet ?_) le_rfl).sub_const _).const_mul _
      exact Set.subset_biUnion_of_mem (u := fun z => S.haloAt z) hz
    refine (Bg.SeparatedIndep.proof Drift (Fin 2 → ℤ) S.μ (fun U => Drift.sigma U)
      (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
      (fun U U' hU => hμ.independent U U' U.isOpen U'.isOpen hU)
      (fun k => ⟨innerSet S k, isOpen_innerSet _⟩) ?_).2 (fun _ => ℝ) _ fun k => hX k
    intro k k' hne x hx y hy
    exact one_le_dist_innerSet hr hne hx hy

end PlanarDrift.Blocks

namespace PlanarDrift

/-- `Sharp.Blocks`, §13.2. -/
theorem Sharp.Blocks.proof_of (hL : Residual.LocalField.Stmt) (hN : Sharp.Numbers.Stmt) :
    Sharp.Blocks.Stmt := by
  intro ω hω μ hμ Q hlaw
  obtain ⟨CL, hCL, hF⟩ := LeadingB.localFacts hL
  obtain ⟨K, hK1, hK⟩ := LeadingB.exists_profile_bound hω
  obtain ⟨C, -, hN⟩ := hN μ Q hlaw
  refine ⟨100, fun A hA => ?_⟩
  obtain ⟨P1, h⟩ := hN A hA
  refine ⟨max P1 1, fun Cst P hCst hP => ?_⟩
  obtain ⟨e1, he1, h⟩ := h Cst P hCst ((le_max_left _ _).trans hP)
  refine ⟨e1, he1, fun η hη hI φ hφ => ?_⟩
  have hP1 : 1 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.contDiff.continuous
  filter_upwards [h η hη hI 1 (32 * CL * K * M) (1 / 100) one_pos (by norm_num)] with n hn
  obtain ⟨R, -, -, hδ⟩ := hn
  set S : Scales := ⟨μ, hμ, Q, η, A, Cst, P, 2 ^ n⟩ with hS
  have hr : 1 ≤ S.r₀ := by simpa using R.le_r₀
  have hlog : 1 ≤ Real.log S.g⁻¹ := by simpa using R.le_log
  have hN4 : 4 ≤ S.N := by
    have h1 : (100 : ℝ) ≤ S.A * S.P := by
      have := mul_le_mul hA hP1 zero_le_one (by linarith : (0 : ℝ) ≤ A)
      simpa [hS] using this
    have h2 : (100 : ℝ) ≤ S.A * S.P * Real.log S.g⁻¹ := by
      have := mul_le_mul h1 hlog zero_le_one (le_trans (by norm_num) h1)
      simpa using this
    have : (4 : ℝ) ≤ S.N := le_trans (by linarith) R.le_N
    exact_mod_cast this
  have F := hF S hη.1 (by linarith) hN4 R.δ_pos.le R.σ_mem
  have hh0 : 0 ≤ S.h := le_trans (div_nonneg (Real.rpow_nonneg R.g_pos.le _) two_pos.le) R.le_h
  exact Blocks.blockPart_facts hω hK hK1 hCL F hlaw hr R.g_pos R.g_le hh0 R.h_le
    (M := M) (fun x => by simpa using hM x) hδ

end PlanarDrift
