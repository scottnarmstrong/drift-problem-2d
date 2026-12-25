module

public import PlanarDrift.Proofs.Residual.LeadingB.Op
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Proofs.Bg.Spaces.Test
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Tools for Section 11, §11.4: the functions `ω_z f` for the partition of unity of §11.4, the
integrals of the local residual as linear functionals of the test field, and the leading field as a
finite sum. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingB

/-! ### The partition of unity -/

lemma exists_profile_bound {ω : Plane → ℝ} (h : IsLatticeProfile ω) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K := by
  have h1 (i : ℕ) : ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K :=
    (h.test.contDiff.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (h.test.compact.iteratedFDeriv i)
  choose K hK using h1
  refine ⟨max 1 (max (K 0) (max (K 1) (K 2))), le_max_left _ _, fun i hi x => (hK i x).trans ?_⟩
  interval_cases i <;> simp

lemma mem_openSquare_of_ne_zero {ω : Plane → ℝ} (h : IsLatticeProfile ω) {z : Fin 2 → ℤ} {y : Plane}
    (hy : ω (y - latticePoint z) ≠ 0) : y ∈ openSquare (latticePoint z) 2 := by
  have := h.test.support (subset_tsupport _ hy)
  intro i
  simpa using this i

/-- The function `ω_z f` is of the class of l.CU.local. -/
lemma isCkTest_cell {ω : Plane → ℝ} (h : IsLatticeProfile ω) {K : ℝ}
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K) {f : Plane → Plane} (hf : ContDiff ℝ 2 f)
    (z : Fin 2 → ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y ∈ openSquare (latticePoint z) 2, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f y‖ ≤ B) :
    IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (K * B))
      (fun y => ω (y - latticePoint z) • f y) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hω : ContDiff ℝ 2 fun y => ω (y - latticePoint z) :=
    (show ContDiff ℝ 2 ω by exact_mod_cast contDiff_infty.1 h.test.contDiff 2).comp
      (contDiff_id.sub contDiff_const)
  have hsub : tsupport (fun y => ω (y - latticePoint z) • f y) ⊆
      (fun y => y - latticePoint z) ⁻¹' tsupport ω := by
    refine closure_minimal (fun y hy => ?_)
      ((isClosed_tsupport ω).preimage (continuous_id.sub continuous_const))
    exact subset_tsupport _ fun h0 => hy (by simp [h0])
  have hsub2 : tsupport (fun y => ω (y - latticePoint z) • f y) ⊆ openSquare (latticePoint z) 2 :=
    fun y hy i => by simpa using h.test.support (hsub hy) i
  refine ⟨hω.smul hf, ?_, fun y hy i => (hsub2 hy i).trans (by norm_num), fun j hj y => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    exact (Spaces.isBounded_openSquare _ _).subset hsub2
  · rw [one_pow, one_mul]
    by_cases hy : y ∈ openSquare (latticePoint z) 2
    · refine (norm_iteratedFDeriv_smul (n := 2) hω hf (K := K) (fun i hi => ?_) (hB y hy)
        hj).trans ?_
      · rw [iteratedFDeriv_comp_sub]; exact hK i hi _
      · have : (2 : ℝ) ^ j ≤ 4 := by interval_cases j <;> norm_num
        gcongr
    · rw [image_eq_zero_of_notMem_tsupport fun hy' =>
        hy (hsub2 (tsupport_iteratedFDeriv_subset j hy'))]
      simp; positivity

/-! ### The local residual as a functional -/

/-- What `Residual.LocalField` says about the data `S`. -/
structure LocalFacts (S : Scales) (C : ℝ) : Prop where
  sigma : S.σ ∈ Icc (1 / 2 : ℝ) 2
  delta : 0 ≤ S.δ
  meas : ∀ z, Measurable fun q : Drift × Plane => S.localField z q.1 q.2
  bound : ∀ z b, ∀ y ∈ openSquare (latticePoint z) 4, ‖S.localField z b y‖ ≤ S.δ
  sigmaMeas : ∀ z (ψ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
    Measurable[Drift.sigma (S.haloAt z)] (S.localInt z ψ)
  le : ∀ z (ψ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
    ∀ b, |S.localInt z ψ b| ≤ C * S.δ * B

lemma localFacts (h : Residual.LocalField.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ S : Scales, 0 < S.η →
    0 < S.r₀ → 4 ≤ S.N → 0 ≤ S.δ → S.σ ∈ Icc (1 / 2 : ℝ) 2 → LocalFacts S C := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun S h1 h2 h3 h4 h5 => ⟨h5, h4, fun z => (h S z h1 h2 h3 h4 h5).1,
    fun z => (h S z h1 h2 h3 h4 h5).2.1, fun z ψ B hψ => ((h S z h1 h2 h3 h4 h5).2.2 ψ B hψ).1,
    fun z ψ B hψ => ((h S z h1 h2 h3 h4 h5).2.2 ψ B hψ).2.2⟩⟩

variable {S : Scales} {C : ℝ}

lemma hasCompactSupport_resolventOp {ψ : Plane → Plane} (h : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (σ : ℝ) : HasCompactSupport (resolventOp σ ψ) :=
  hc.mono' fun y hy => by
    by_contra h'
    exact hy (resolventOp_eq_zero h _ h')

lemma integrable_inner_of_bound {e f : Plane → Plane} {D : ℝ} (he : Measurable e)
    (hf : Continuous f) (hc : HasCompactSupport f) (h : ∀ y, f y ≠ 0 → ‖e y‖ ≤ D) :
    Integrable fun y => ⟪e y, f y⟫ := by
  have hi : Integrable fun y => D * ‖f y‖ :=
    ((hf.integrable_of_hasCompactSupport hc).norm).const_mul _
  refine hi.mono' (he.inner hf.measurable).aestronglyMeasurable (.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · simp [hy]
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _))

lemma measurable_slice {e : Drift → Plane → Plane}
    (h : Measurable fun q : Drift × Plane => e q.1 q.2) (b : Drift) : Measurable (e b) :=
  h.comp measurable_prodMk_left

lemma LocalFacts.integrable (F : LocalFacts S C) (z : Fin 2 → ℤ) {ψ : Plane → Plane} {B : ℝ}
    (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ) (b : Drift) :
    Integrable fun y => ⟪S.localField z b y, resolventOp S.σ ψ y⟫ := by
  have h2 : ContDiff ℝ 2 ψ := hψ.contDiff
  have hm : Measurable (S.localField z b) := measurable_slice (F.meas z) b
  have hc : Continuous (resolventOp S.σ ψ) := continuous_resolventOp h2 F.sigma
  have hs : HasCompactSupport (resolventOp S.σ ψ) := hasCompactSupport_resolventOp h2 hψ.compact _
  have hb : ∀ y, resolventOp S.σ ψ y ≠ 0 → ‖S.localField z b y‖ ≤ S.δ := by
    intro y hy
    refine F.bound z b y (hψ.support ?_)
    by_contra h
    exact hy (resolventOp_eq_zero h2 _ h)
  exact integrable_inner_of_bound hm hc hs hb

lemma LocalFacts.localInt_smul (F : LocalFacts S C) (z : Fin 2 → ℤ) {ψ : Plane → Plane}
    (hψ : ContDiff ℝ 2 ψ) (c : ℝ) (b : Drift) :
    S.localInt z (fun y => c • ψ y) b = c * S.localInt z ψ b := by
  unfold Scales.localInt
  simp only [resolventOp_smul hψ F.sigma, inner_smul_right]
  exact integral_const_mul _ _

lemma LocalFacts.localInt_add (F : LocalFacts S C) (z : Fin 2 → ℤ) {ψ ψ' : Plane → Plane}
    {B B' : ℝ} (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ)
    (hψ' : IsCkTest 2 1 (openSquare (latticePoint z) 4) B' ψ') (b : Drift) :
    S.localInt z (fun y => ψ y + ψ' y) b = S.localInt z ψ b + S.localInt z ψ' b := by
  unfold Scales.localInt
  simp only [resolventOp_add hψ.contDiff hψ'.contDiff F.sigma, inner_add_right]
  exact integral_add (F.integrable z hψ b) (F.integrable z hψ' b)

lemma localInt_zero (S : Scales) (z : Fin 2 → ℤ) (b : Drift) : S.localInt z (fun _ => 0) b = 0 := by
  simp [Scales.localInt, resolventOp_const]

/-! ### Finitely many lattice points -/

/-- The lattice points at distance at most `ρ` from `c` in each coordinate. -/
noncomputable def near (c : Plane) (ρ : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc ⌈c i - ρ⌉ ⌊c i + ρ⌋

lemma mem_near {c : Plane} {ρ : ℝ} {z : Fin 2 → ℤ} : z ∈ near c ρ ↔ ∀ i, |(z i : ℝ) - c i| ≤ ρ := by
  simp only [near, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

lemma card_near_le {c : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ) : ((near c ρ).card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  have h (i : Fin 2) : ((Finset.Icc ⌈c i - ρ⌉ ⌊c i + ρ⌋).card : ℝ) ≤ 2 * ρ + 1 := by
    rw [Int.card_Icc]
    rcases le_total (⌊c i + ρ⌋ + 1 - ⌈c i - ρ⌉) 0 with h0 | h0
    · rw [Int.toNat_of_nonpos h0]; push_cast; linarith
    · have e : (((⌊c i + ρ⌋ + 1 - ⌈c i - ρ⌉).toNat : ℕ) : ℝ) =
          ((⌊c i + ρ⌋ + 1 - ⌈c i - ρ⌉ : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [e]; push_cast
      linarith [Int.floor_le (c i + ρ), Int.le_ceil (c i - ρ)]
  rw [near, Fintype.card_piFinset, Fin.prod_univ_two]
  push_cast
  rw [sq]
  exact mul_le_mul (h 0) (h 1) (by positivity) (by positivity)

/-! ### The leading field -/

/-- `ω_z φ(h ·)`. -/
@[expose] noncomputable def cellFun (S : Scales) (ω : Plane → ℝ) (φ : Plane → Plane)
    (z : Fin 2 → ℤ) : Plane → Plane := fun y => ω (y - latticePoint z) • φ (S.h • y)

/-- The points `z` which matter for a function with support in `B_ρ(x)`, in units of `r`. -/
lemma cellFun_eq_zero {ω : Plane → ℝ} (hω : IsLatticeProfile ω) (hh : 0 < S.h)
    {φ : Plane → Plane} {x : Plane} {ρ : ℝ} (hφ : tsupport φ ⊆ Metric.ball x ρ) {z : Fin 2 → ℤ}
    (hz : z ∉ near (S.h⁻¹ • x) (ρ / S.h + 1)) : cellFun S ω φ z = fun _ => 0 := by
  funext y
  by_contra hne
  obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 hne
  refine hz (mem_near.2 fun i => ?_)
  have a1 := mem_openSquare_of_ne_zero hω h1 i
  have a2 : ‖S.h • y - x‖ < ρ := by
    simpa [dist_eq_norm] using hφ (subset_tsupport _ h2)
  have a3 : |S.h * y i - x i| < ρ := by
    have := PiLp.norm_apply_le (S.h • y - x) i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
    linarith
  have a4 : |y i - S.h⁻¹ * x i| < ρ / S.h := by
    rw [lt_div_iff₀ hh, ← abs_of_pos hh, ← abs_mul, abs_of_pos hh]
    convert a3 using 2
    field_simp
  have e : (z i : ℝ) - (S.h⁻¹ • x) i = (y i - S.h⁻¹ * x i) - (y i - latticePoint z i) := by
    simp [latticePoint]
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

lemma leading_eq_sum {ω : Plane → ℝ} {φ : Plane → Plane} {s : Finset (Fin 2 → ℤ)}
    (hs : ∀ z ∉ s, cellFun S ω φ z = fun _ => 0) (b : Drift) :
    S.leading ω b φ = S.h * ∑ z ∈ s, S.localInt z (cellFun S ω φ z) b := by
  unfold Scales.leading
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
  by_contra h
  refine hz ?_
  change S.localInt z (cellFun S ω φ z) b = 0
  rw [hs z h, localInt_zero]

/-- The derivatives of `φ(h ·)`, for `h ≤ t`. -/
lemma dilate_bound {φ : Plane → Plane} {n : ℕ} {t A : ℝ} {U : Set Plane}
    (hφ : IsCkTest n t U A φ) (hh : 0 ≤ S.h) (ht : 0 < t) :
    ContDiff ℝ n (fun y => φ (S.h • y)) ∧ ∀ i ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ i (fun y => φ (S.h • y)) y‖ ≤ (S.h / t) ^ i * A := by
  refine ⟨hφ.contDiff.comp (contDiff_const_smul _), fun i hi y => ?_⟩
  rw [norm_iteratedFDeriv_dilate hφ.contDiff hh hi, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact hφ.bound i hi _

lemma isOpen_haloAt (z : Fin 2 → ℤ) : IsOpen (S.haloAt z) := Spaces.isOpen_openSquare _ _

lemma IsCkTest.nonneg {φ : Plane → Plane} {n : ℕ} {t A : ℝ} {U : Set Plane}
    (hφ : IsCkTest n t U A φ) : 0 ≤ A := by
  have := hφ.bound 0 (Nat.zero_le _) 0
  rw [pow_zero, one_mul] at this
  exact (norm_nonneg _).trans this

lemma isCkTest_cellFun {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {K : ℝ}
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K) {φ : Plane → Plane} {t A : ℝ} {U : Set Plane}
    (hφ : IsCkTest 4 t U A φ) (hh : 0 ≤ S.h) (ht : 0 < t) (hht : S.h ≤ t) (z : Fin 2 → ℤ) :
    IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (K * A)) (cellFun S ω φ z) := by
  obtain ⟨h1, h2⟩ := dilate_bound hφ hh ht
  refine isCkTest_cell hω hK (h1.of_le (by norm_num)) z (IsCkTest.nonneg hφ)
    fun y _ i hi => (h2 i (by omega) y).trans ?_
  exact mul_le_of_le_one_left (IsCkTest.nonneg hφ)
    (pow_le_one₀ (by positivity) ((div_le_one ht).2 hht))

end PlanarDrift.LeadingB
