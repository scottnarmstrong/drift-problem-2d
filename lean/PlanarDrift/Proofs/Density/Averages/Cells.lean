module

public import PlanarDrift.Statements.Density.Averages
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A partition of unity by squares of side `s`, for the integrals of `η u b` against a smooth field
(§10.3 and §10.4). It is used for `Density.Subdivision` and for `Density.KernelSum`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.DensAv

/-- The points `k ∈ ℤ²` with `|k_i| ≤ n`. -/
def box (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

lemma mem_box {n : ℕ} {k : Fin 2 → ℤ} : k ∈ box n ↔ ∀ i, |k i| ≤ n := by
  simp [box, abs_le]

lemma card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  have h : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by omega
  simp [box, Fintype.card_piFinset, h]

/-- The centres of the cells. -/
noncomputable def centre (x : Plane) (s : ℝ) (k : Fin 2 → ℤ) : Plane :=
  x + (s / 2) • latticePoint k

lemma centre_def (x : Plane) (s : ℝ) (k : Fin 2 → ℤ) :
    centre x s k = x + (s / 2) • latticePoint k := by rw [centre]

lemma centre_apply (x : Plane) (s : ℝ) (k : Fin 2 → ℤ) (i : Fin 2) :
    centre x s k i = x i + s / 2 * k i := by
  simp [centre, latticePoint]

lemma averageBound_nonneg (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) :
    0 ≤ averageBound η b r z := Real.sInf_nonneg fun _ h => h.1

lemma averageBound_le {η : ℝ} {b : Plane → Plane} {r : ℝ} {z : Plane} {M : ℝ}
    (h : M ∈ averageBounds η b r z) : averageBound η b r z ≤ M :=
  csInf_le ⟨0, fun _ h => h.1⟩ h

lemma norm_iteratedFDeriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} {i : ℕ} (hF : ContDiff ℝ i F) (c : Plane) (t : ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ i (fun x => F (c + t • x)) x‖ =
      |t| ^ i * ‖iteratedFDeriv ℝ i F (c + t • x)‖ := by
  have h1 : ContDiff ℝ i fun y => F (c + y) := hF.comp (contDiff_const.add contDiff_id)
  have h2 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) t h1) x
  rw [h2, norm_smul, iteratedFDeriv_comp_add_left, norm_pow, Real.norm_eq_abs]

/-- The product of a function and a field with bounded derivatives. -/
lemma norm_iteratedFDeriv_smul_le_of {f : Plane → ℝ} {F : Plane → Plane} {A B : ℝ}
    (hf : ContDiff ℝ 2 f) (hF : ContDiff ℝ 2 F) (hA : 0 ≤ A)
    (h : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (H : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ B) (i : ℕ) (hi : i ≤ 2) (x : Plane) :
    ‖iteratedFDeriv ℝ i (fun x => f x • F x) x‖ ≤ 4 * (A * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (H 0 (by norm_num) 0)
  have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_smul_le hf hF x hi').trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        have := Finset.mem_range.1 hj
        gcongr
        exacts [h j (by omega) x, H (i - j) (by omega) x]
    _ = 2 ^ i * (A * B) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ 2 * (A * B) := by gcongr; norm_num
    _ = _ := by norm_num

lemma exists_bound_of_test {U : Set Plane} {ω : Plane → ℝ} (hω : IsTest U ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ C := fun i =>
    (hω.contDiff.continuous_iteratedFDeriv (by exact_mod_cast
      le_top)).bounded_above_of_compact_support
      (hω.compact.iteratedFDeriv i)
  choose C hC using h
  refine ⟨|C 0| + |C 1| + |C 2| + 1, by positivity, fun i hi x => (hC i x).trans ?_⟩
  have h0 := abs_nonneg (C 0)
  have h1 := abs_nonneg (C 1)
  have h2 := abs_nonneg (C 2)
  interval_cases i
  · linarith [le_abs_self (C 0)]
  · linarith [le_abs_self (C 1)]
  · linarith [le_abs_self (C 2)]

/-- The localized fields are admissible. -/
lemma isAdmissible_cell {ω : Plane → ℝ} (hω : IsTest (openSquare 0 2) ω) {C : ℝ} (hC : 0 < C)
    (hωC : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ C) {G : Plane → Plane} {s A : ℝ} (hs : 0 < s)
    (hA : 0 < A) (hG : ContDiff ℝ 2 G) (hGA : ∀ i ≤ 2, ∀ x, s ^ i * ‖iteratedFDeriv ℝ i G x‖ ≤ A)
    (z : Plane) :
    IsAdmissible fun x => (16 * C * A)⁻¹ • ω ((2 : ℝ) • x) • G (z + s • x) := by
  have hω2 : ContDiff ℝ 2 ω := hω.contDiff.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h1 : ContDiff ℝ 2 fun x : Plane => ω ((0 : Plane) + (2 : ℝ) • x) :=
    hω2.comp (contDiff_const.add (contDiff_id.const_smul _))
  have h2 : ContDiff ℝ 2 fun x : Plane => G (z + s • x) :=
    hG.comp (contDiff_const.add (contDiff_id.const_smul _))
  simp only [zero_add] at h1
  have h3 : ContDiff ℝ 2 fun x : Plane => ω ((2 : ℝ) • x) • G (z + s • x) := h1.smul h2
  refine ⟨h3.const_smul _, ?_, fun i hi x => ?_⟩
  · refine (closure_mono (t := (fun x : Plane => (2 : ℝ) • x) ⁻¹' tsupport ω)
      fun x hx => ?_).trans ?_
    · refine subset_tsupport _ fun h => hx ?_
      simp [h]
    · rw [((isClosed_tsupport ω).preimage (by fun_prop)).closure_eq]
      intro x hx i
      have := hω.support hx i
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul] at this ⊢
      norm_num at this
      linarith
  · have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
    have e := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := (16 * C * A)⁻¹)
      ((h3.of_le hi').contDiffAt (x := x))
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hb := norm_iteratedFDeriv_smul_le_of h1 h2 (A := 4 * C) (B := A) (by positivity)
      (fun j hj y => ?_) (fun j hj y => ?_) i hi x
    · calc _ ≤ (16 * C * A)⁻¹ * (4 * (4 * C * A)) := by gcongr
        _ = 1 := by field_simp; norm_num
    · have h := norm_iteratedFDeriv_affine
        (hω2.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 2)) 0 2 y
      simp only [zero_add] at h
      rw [h, abs_two]
      gcongr
      · calc (2 : ℝ) ^ j ≤ 2 ^ 2 := by gcongr; norm_num
          _ = 4 := by norm_num
      · exact hωC j hj _
    · rw [norm_iteratedFDeriv_affine (hG.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 2)),
        abs_of_pos hs]
      exact hGA j hj _

/-- The integral of `η u b` against a field `G` with support near `x` is a sum over squares of side
`s` with the numbers `𝖬_s`. -/
theorem exists_abs_integral_le (hAv : Density.AverageBound.Stmt) :
    ∃ K : ℝ, 0 < K ∧ ∀ (η s A lam : ℝ) (n : ℕ) (b G : Plane → Plane) (x : Plane) (u : Plane → ℝ),
      0 ≤ η → 0 < s → 0 < A → Measurable b → (∀ y, ‖b y‖ ≤ 1) → ContDiff ℝ 2 G →
      (∀ i ≤ 2, ∀ y, s ^ i * ‖iteratedFDeriv ℝ i G y‖ ≤ A) →
      (∀ y, G y ≠ 0 → ∀ i, |y i - x i| < s / 2 * n) →
      (∀ k ∈ box n, ∃ θ ∈ Icc (0 : ℝ) 1, ∃ p, IsFamilySol η b s (centre x s k) θ lam u p) →
      |∫ y, ⟪G y, (η * u y) • b y⟫| ≤ ∑ k ∈ box n, K * A * s *
        (averageBound η b s (centre x s k) *
          ((avgNorm 4 (centre x s k) (3 * s) u).toReal + |lam|)) := by
  obtain ⟨ω, hω, -, hsum, -⟩ := Bg.LatticePartition.proof
  obtain ⟨C, hC, hωC⟩ := exists_bound_of_test hω
  obtain ⟨C₁, hAv⟩ := hAv.1
  refine ⟨16 * C, by positivity, fun η s A lam n b G x u hη hs hA hb hb1 hG hGA hsupp hu => ?_⟩
  have hw : ∀ (k : Fin 2 → ℤ) (y : Plane), (2 : ℝ) • s⁻¹ • (y - centre x s k) =
      (2 * s⁻¹) • (y - x) - latticePoint k := fun k y => by
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, centre_apply, smul_eq_mul]
    simp only [latticePoint]
    field_simp
    ring
  have hωout : ∀ y, y ∉ openSquare 0 2 → ω y = 0 := fun y hy => by
    by_contra h
    exact hy (hω.support (subset_tsupport _ h))
  -- the partition of unity on the support of `G`
  have hpart : ∀ y, ⟪G y, (η * u y) • b y⟫ = ∑ k ∈ box n,
      ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) * ⟪G y, (η * u y) • b y⟫ := fun y => by
    by_cases hy : G y = 0
    · simp [hy]
    rw [← Finset.sum_mul]
    have h1 : ∑ k ∈ box n, ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) = 1 := by
      simp only [hw]
      rw [← hsum ((2 * s⁻¹) • (y - x))]
      refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
      rw [Finset.mem_coe, mem_box]
      intro i
      have h2 : (2 * s⁻¹) • (y - x) - latticePoint k ∈ openSquare 0 2 := by
        by_contra h
        exact hk (hωout _ h)
      have h3 := h2 i
      have h4 := hsupp y hy i
      simp only [latticePoint, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        sub_zero] at h3
      have h5 : |2 * s⁻¹ * (y i - x i)| < n := by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc _ < 2 * s⁻¹ * (s / 2 * n) := by gcongr
          _ = n := by field_simp
      have h6 : |(k i : ℝ)| < n + 1 := by
        have := abs_sub_abs_le_abs_sub (k i : ℝ) (2 * s⁻¹ * (y i - x i))
        rw [abs_sub_comm] at this
        linarith
      have h7 : |k i| < n + 1 := by exact_mod_cast h6
      omega
    rw [h1, one_mul]
  have hG0 : ∀ y, ‖G y‖ ≤ A := fun y => by simpa using hGA 0 (by norm_num) y
  have hω0 : ∀ y, ‖ω y‖ ≤ C := fun y => by simpa using hωC 0 (by norm_num) y
  -- each term is integrable
  have hint : ∀ k ∈ box n, Integrable fun y =>
      ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) * ⟪G y, (η * u y) • b y⟫ := fun k hk => by
    obtain ⟨θ, -, p, hp⟩ := hu k hk
    have hU := (Norms.isOpen_openSquare (centre x s k) (3 * s)).measurableSet
    have hu1 : IntegrableOn u (openSquare (centre x s k) (3 * s)) :=
      hp.isH1.memLp.integrable (by norm_num)
    have hle : (Function.support fun y => ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) *
        ⟪G y, (η * u y) • b y⟫) ⊆ openSquare (centre x s k) (3 * s) := fun y hy i => by
      have h1 : (2 : ℝ) • s⁻¹ • (y - centre x s k) ∈ openSquare 0 2 := by
        by_contra h
        exact hy (by simp [hωout _ h])
      have h2 := h1 i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero,
        abs_mul, abs_two, abs_inv, abs_of_pos hs] at h2
      have h3 : s⁻¹ * |y i - centre x s k i| < 1 := by linarith
      rw [inv_mul_lt_iff₀ hs] at h3
      linarith
    rw [← integrableOn_iff_integrable_of_support_subset hle]
    have hm : AEStronglyMeasurable (fun y => ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) *
        ⟪G y, η • b y⟫) (volume.restrict (openSquare (centre x s k) (3 * s))) :=
      (hω.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable.mul
        (hG.continuous.aestronglyMeasurable.inner (hb.const_smul η).aestronglyMeasurable)
    refine (hu1.bdd_mul (c := C * (A * η)) hm (ae_of_all _ fun y => ?_)).congr
      (ae_of_all _ fun y => ?_)
    · rw [norm_mul]
      gcongr
      · exact hω0 _
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hη]
        gcongr
        · exact hG0 y
        · exact mul_le_of_le_one_right hη (hb1 y)
    · simp only [inner_smul_right]; ring
  rw [integral_congr_ae (ae_of_all _ hpart), integral_finsetSum _ hint]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  obtain ⟨θ, hθ, p, hp⟩ := hu k hk
  have h := (hAv η s b (centre x s k) hη hs hb hb1).1.2 _ θ lam u p
    (isAdmissible_cell hω hC hωC hs hA hG hGA (centre x s k)) hθ hp
  have e : ∀ y, ⟪(16 * C * A)⁻¹ • ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) •
      G (centre x s k + s • s⁻¹ • (y - centre x s k)), (η * u y) • b y⟫ = (16 * C * A)⁻¹ *
      (ω ((2 : ℝ) • s⁻¹ • (y - centre x s k)) * ⟪G y, (η * u y) • b y⟫) := fun y => by
    rw [smul_inv_smul₀ hs.ne', add_sub_cancel, real_inner_smul_left, real_inner_smul_left]
  simp only [e] at h
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity : 0 < (16 * C * A)⁻¹),
    ← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans (le_of_eq (by ring))

end PlanarDrift.DensAv
