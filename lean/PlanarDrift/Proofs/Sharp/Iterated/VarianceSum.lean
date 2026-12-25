module

public import PlanarDrift.Proofs.Residual.LeadingA.Cells
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Statements.Sharp.Iterated
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! `Sharp.VarianceSum`, §13.2: the variance of `S_r(φ)` is `h² ∑ φ(hy)²` times the sum of the
covariances of the `ξ_z`, up to `C h N³ δ² = o(g)`. The covariances depend on the difference only
and vanish for `|z|_∞ > N`, so `φ(h(y+z))` may be replaced by `φ(hy)`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace PlanarDrift

namespace VarianceSum

open LeadingLocal

/-- The double sum with weights `a`, which vanish off `s`, and covariances `γ`, which vanish off the
box: `a (z + w)` is replaced by `a z`. -/
lemma sum_pairs_sub_le {γ a : (Fin 2 → ℤ) → ℝ} {m M d : ℝ} {N : ℕ} {s : Finset (Fin 2 → ℤ)}
    (hm : ∀ w, |γ w| ≤ m) (h0 : ∀ w ∉ box N, γ w = 0) (ha : ∀ z ∉ s, a z = 0)
    (hM : ∀ z, |a z| ≤ M) (hd : ∀ z, ∀ w ∈ box N, |a (z + w) - a z| ≤ d) :
    |∑ z ∈ s, ∑ z' ∈ s, a z * a z' * γ (z' - z) - (∑ z ∈ s, a z ^ 2) * ∑ w ∈ box N, γ w| ≤
      s.card * ((2 * N + 1) ^ 2 * (M * d * m)) := by
  classical
  have h1 : ∀ z, ∑ z' ∈ s, a z * a z' * γ (z' - z) =
      ∑ w ∈ box N, a z * a (z + w) * γ w := fun z => by
    have e1 : ∑ w ∈ box N, a z * a (z + w) * γ w =
        ∑ w ∈ (box N).filter (fun w => z + w ∈ s), a z * a (z + w) * γ w := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hn => ?_).symm
      rw [ha _ fun h => hn (Finset.mem_filter.2 ⟨hw, h⟩)]
      ring
    rw [e1]
    symm
    refine Finset.sum_of_injOn (fun w => z + w) (fun _ _ _ _ h => add_left_cancel h)
      (fun w hw => (Finset.mem_filter.1 hw).2) (fun z' hz' hn => ?_) fun w _ => by simp
    rw [h0 (z' - z) fun hb => hn ⟨z' - z, by simp [hb, hz'], by simp⟩, mul_zero]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (M * d * m) fun w hw => ?_).trans_eq ?_)
  · have e : a z * a (z + w) * γ w - a z ^ 2 * γ w = a z * (a (z + w) - a z) * γ w := by ring
    rw [e, abs_mul, abs_mul]
    have h2 := hd z w hw
    have h3 : 0 ≤ d := (abs_nonneg _).trans h2
    exact mul_le_mul (mul_le_mul (hM z) h2 (abs_nonneg _) hM0) (hm w) (abs_nonneg _)
      (by positivity)
  · rw [card_box, nsmul_eq_mul]
    push_cast
    rfl

/-- What is used of a test function: a bound, a Lipschitz constant and a radius of the support. -/
lemma exists_bounds {φ : Plane → ℝ} (hφ : IsTest univ φ) : ∃ M L ρ : ℝ, 0 < M ∧ 0 < L ∧ 0 < ρ ∧
    (∀ x, |φ x| ≤ M) ∧ (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) ∧ ∀ x, φ x ≠ 0 → ‖x‖ ≤ ρ := by
  obtain ⟨M, hM⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.compact
  obtain ⟨L, hL⟩ := hφ.contDiff.lipschitzWith_of_hasCompactSupport hφ.compact (by simp)
  obtain ⟨ρ, hρ⟩ := hφ.compact.isCompact.isBounded.subset_closedBall 0
  refine ⟨max M 1, max L 1, max ρ 1, by positivity, by positivity, by positivity,
    fun x => (hM x).trans (le_max_left _ _), fun x y => ?_, fun x hx => ?_⟩
  · refine (hL.norm_sub_le x y).trans ?_
    gcongr
    exact le_max_left _ _
  · simpa using (mem_closedBall_zero_iff.1 (hρ (subset_tsupport _ hx))).trans (le_max_left ρ 1)

/-- The points `z` with `|h z| ≤ ρ` are in a box with at most `C h⁻²` points. -/
lemma exists_box {h ρ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hρ : 0 < ρ) : ∃ K : ℕ,
    (∀ z : Fin 2 → ℤ, ‖h • latticePoint z‖ ≤ ρ → z ∈ box K) ∧
      h ^ 2 * ((box K).card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  refine ⟨⌊ρ / h⌋₊, fun z hz => mem_box.2 fun i => ?_, ?_⟩
  · have h1 := (PiLp.norm_apply_le (h • latticePoint z) i).trans hz
    simp only [latticePoint, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hh] at h1
    have h2 : (((z i).natAbs : ℕ) : ℝ) ≤ ρ / h := by
      rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ hh]
      linarith
    have := Nat.le_floor h2
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · have h1 : (⌊ρ / h⌋₊ : ℝ) ≤ ρ / h := Nat.floor_le (by positivity)
    have h2 : h * (2 * (⌊ρ / h⌋₊ : ℝ) + 1) ≤ 2 * ρ + 1 := by
      calc h * (2 * (⌊ρ / h⌋₊ : ℝ) + 1) ≤ h * (2 * (ρ / h) + 1) := by gcongr
        _ = 2 * ρ + h := by field_simp
        _ ≤ _ := by linarith
    rw [card_box]
    push_cast
    rw [← mul_pow]
    gcongr

/-- `h N³ δ² = o(g)`, by the bounds of `Sharp.Numbers` with the exponent `1/100`. -/
lemma error_le {g h N δ K E ε : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hh : 0 ≤ h) (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hK : 1 ≤ K) (hE : E ≤ ε * K) (h1 : h ≤ g ^ (1 / 10 : ℝ))
    (h2 : K * N ≤ g ^ (-(1 / 100) : ℝ)) (h3 : K * δ ≤ g ^ (1 / 2 - 1 / 100 : ℝ)) :
    E * (h * N ^ 3 * δ ^ 2) ≤ ε * g := by
  have h4 : N ≤ g ^ (-(1 / 100) : ℝ) := (le_mul_of_one_le_left hN hK).trans h2
  have h5 : δ ≤ g ^ (1 / 2 - 1 / 100 : ℝ) := (le_mul_of_one_le_left hδ hK).trans h3
  calc E * (h * N ^ 3 * δ ^ 2) ≤ ε * K * (h * N ^ 3 * δ ^ 2) := by gcongr
    _ = ε * (h * (K * N) * N ^ 2 * δ ^ 2) := by ring
    _ ≤ ε * (g ^ (1 / 10 : ℝ) * g ^ (-(1 / 100) : ℝ) * (g ^ (-(1 / 100) : ℝ)) ^ 2 *
          (g ^ (1 / 2 - 1 / 100 : ℝ)) ^ 2) := by gcongr
    _ = ε * g ^ (21 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le,
          ← Real.rpow_add hg, ← Real.rpow_add hg, ← Real.rpow_add hg]
        norm_num
    _ ≤ ε * g ^ (1 : ℝ) := by
        gcongr ε * ?_
        exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    _ = _ := by rw [Real.rpow_one]

/-- The variance of `S_r(φ)` as a double sum. -/
lemma variance_testSum (S : Scales) (ω φ : Plane → ℝ) {s : Finset (Fin 2 → ℤ)}
    (hs : ∀ z ∉ s, φ (S.h • latticePoint z) = 0)
    (h2 : ∀ z, MemLp (S.localCell ω (EuclideanSpace.single 0 1) z) 2 S.μ) :
    Var[S.testSum ω φ; S.μ] = S.h ^ 2 * ∑ z ∈ s, ∑ z' ∈ s,
      φ (S.h • latticePoint z) * φ (S.h • latticePoint z') *
        cov[S.localCell ω (EuclideanSpace.single 0 1) z,
          S.localCell ω (EuclideanSpace.single 0 1) z'; S.μ] := by
  set X := S.localCell ω (EuclideanSpace.single 0 1)
  have e : S.testSum ω φ = fun b => S.h * ((∑ z ∈ s, φ (S.h • latticePoint z) * X z b) -
      ∑ z ∈ s, φ (S.h • latticePoint z) * ∫ d, X z d ∂S.μ) := by
    funext b
    rw [Scales.testSum, finsum_eq_sum_of_support_subset (s := s), ← Finset.sum_sub_distrib]
    · simp only [mul_sub, X]
    · intro z hz
      by_contra h
      exact hz (by simp only [hs z h, zero_mul])
  have h3 : ∀ z, MemLp (fun b => φ (S.h • latticePoint z) * X z b) 2 S.μ :=
    fun z => (h2 z).const_mul _
  rw [e, variance_const_mul,
    variance_sub_const (memLp_finsetSum s fun z _ => h3 z).aestronglyMeasurable,
    variance_fun_sum' fun z _ => h3 z]
  refine congrArg (S.h ^ 2 * ·) (Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun z' _ => ?_)
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

end VarianceSum

open VarianceSum LeadingLocal SharpFrame in
/-- §13.2. -/
theorem Sharp.VarianceSum.proof_of (hNum : Sharp.Numbers.Stmt) (hF : Residual.LocalField.Stmt)
    (hSh : Residual.LocalShift.Stmt) : Sharp.VarianceSum.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, hC, hF⟩ := hF
  obtain ⟨B, hB, hψ⟩ := exists_isCkTest_cell hω
  obtain ⟨Cp, -, hNum⟩ := hNum μ Q hμ
  refine ⟨100, fun A hA => ?_⟩
  have hP : AtAllLengths μ Q A fun S => ∀ r, 1 ≤ (S r).P :=
    ⟨1, fun Cst P _ hP => ⟨1, one_pos, fun _ _ _ _ => hP⟩⟩
  refine atAll_mono (atAll_and (hNum A hA) hP) ?_
  rintro Cst P η - hη - ⟨hNum, hP⟩ φ hφ ε hε
  obtain ⟨M, L, ρ, hM, hL, hρ, hφM, hφL, hφρ⟩ := exists_bounds hφ
  set E := (2 * ρ + 1) ^ 2 * (18 * M * L * (C * B) ^ 2) with hE
  filter_upwards [hNum (1 / 2) (max 1 (E / ε)) (1 / 100) (by norm_num) (by norm_num)] with n hn
  obtain ⟨hreg, -, hn2, hn3⟩ := hn
  have hP1 : 1 ≤ P := hP 1
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, 2 ^ n⟩
  change |Var[S.testSum ω φ; S.μ] - _| ≤ _
  have hg := hreg.g_pos
  have hl := hreg.le_log
  have hr2 := hreg.le_r₀
  norm_num only at hl hr2
  have hr1 : 1 ≤ S.r₀ := by linarith only [hr2]
  have hr0 : 0 < S.r₀ := by linarith only [hr1]
  have hδ := hreg.δ_pos.le
  have hN4 : 4 ≤ S.N := by
    have h1 : A * P * Real.log S.g⁻¹ ≤ S.N := hreg.le_N
    have h2 : 100 * 1 * 1 ≤ A * P * Real.log S.g⁻¹ :=
      mul_le_mul (mul_le_mul hA hP1 (by norm_num) (by linarith)) (by linarith only [hl])
        (by norm_num) (by positivity)
    have : (4 : ℝ) ≤ S.N := by linarith only [h1, h2]
    exact_mod_cast this
  have hh : 0 < S.h := lt_of_lt_of_le (by positivity) hreg.le_h
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hh1 : S.h ≤ 1 := hreg.h_le.trans (Real.rpow_le_one hg.le hg1 (by norm_num))
  -- the variables
  set p : Plane := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hX := fun z => (hF S z hη hr0 hN4 hδ hreg.σ_mem).2.2 _ B (hψ p hp z)
  have hXs : ∀ z, Measurable[Drift.sigma (S.haloAt z)] (S.localCell ω p z) := fun z => (hX z).1
  have hXm : ∀ z, Measurable (S.localCell ω p z) := fun z =>
    (hXs z).mono (Drift.sigma_le (measurableSet_haloAt S z)) le_rfl
  set m := C * S.δ * B
  have hm0 : 0 ≤ m := by positivity
  have hXn : ∀ z, eLpNorm (S.localCell ω p z) 2 S.μ ≤ ENNReal.ofReal m := fun z =>
    eLpNorm_le_of_bound (hXm z) (hX z).2.2
  have hX2 := fun z => memLp_of_eLpNorm_le (hXn z)
  set γ : (Fin 2 → ℤ) → ℝ := fun w => cov[S.localCell ω p 0, S.localCell ω p w; S.μ]
  have hγ0 : ∀ w ∉ box S.N, γ w = 0 := fun w hw => cov_localCell_eq_zero hμ hr1 hXs hX2 hw
  have hγm : ∀ w, |γ w| ≤ m * m := fun w =>
    abs_cov_le_mul (hX2 0) (hX2 w) hm0 hm0 (hXn 0) (hXn w)
  -- the weights
  obtain ⟨K, hK, hKc⟩ := exists_box hh hh1 hρ
  set a : (Fin 2 → ℤ) → ℝ := fun z => φ (S.h • latticePoint z)
  have ha : ∀ z ∉ box K, a z = 0 := fun z hz => by
    by_contra h
    exact hz (hK z (hφρ _ h))
  have hd : ∀ z, ∀ w ∈ box S.N, |a (z + w) - a z| ≤ L * (S.h * (2 * S.N)) := fun z w hw => by
    refine (hφL _ _).trans ?_
    have e : S.h • latticePoint (z + w) - S.h • latticePoint z = S.h • latticePoint w := by
      rw [← smul_sub]
      congr 1
      ext i
      simp [latticePoint]
    rw [e, norm_smul, Real.norm_of_nonneg hh.le]
    gcongr
    exact norm_latticePoint_le hw
  have e1 : ∑ᶠ z : Fin 2 → ℤ, φ (S.h • latticePoint z) ^ 2 = ∑ z ∈ box K, a z ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    by_contra h
    exact hz (by simp only [show φ (S.h • latticePoint z) = 0 from ha z h]; norm_num)
  have e2 : S.covSum ω p = ∑ w ∈ box S.N, γ w := rfl
  have e3 : Var[S.testSum ω φ; S.μ] =
      S.h ^ 2 * ∑ z ∈ box K, ∑ z' ∈ box K, a z * a z' * γ (z' - z) := by
    rw [variance_testSum S ω φ ha hX2]
    exact congrArg (S.h ^ 2 * ·) (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl
      fun z' _ => by rw [cov_localCell_shift hSh hω hμ hη hr0 hN4 hδ hp hXm z z'])
  rw [e3, e1, e2, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S.h ^ 2)]
  have key := sum_pairs_sub_le hγm hγ0 ha (fun z => hφM _) hd
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hN4
  have h5 : (2 * (S.N : ℝ) + 1) ^ 2 ≤ 9 * S.N ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (show 2 * (S.N : ℝ) + 1 ≤ 3 * S.N by linarith only [hN1])
      2).trans_eq (by ring)
  have hD0 : 0 ≤ M * (L * (S.h * (2 * S.N))) * (m * m) :=
    mul_nonneg (by positivity) (mul_self_nonneg m)
  calc _ ≤ S.h ^ 2 * ((box K).card *
          ((2 * S.N + 1) ^ 2 * (M * (L * (S.h * (2 * S.N))) * (m * m)))) := by gcongr
    _ = S.h ^ 2 * (box K).card *
          ((2 * S.N + 1) ^ 2 * (M * (L * (S.h * (2 * S.N))) * (m * m))) := by ring
    _ ≤ (2 * ρ + 1) ^ 2 * (9 * S.N ^ 2 * (M * (L * (S.h * (2 * S.N))) * (m * m))) :=
        mul_le_mul hKc (mul_le_mul_of_nonneg_right h5 hD0) (mul_nonneg (sq_nonneg _) hD0)
          (sq_nonneg _)
    _ = E * (S.h * S.N ^ 3 * S.δ ^ 2) := by rw [hE]; ring
    _ ≤ ε * S.g := by
        refine error_le hg hg1 hh.le (by positivity) hδ hε (le_max_left _ _) ?_ hreg.h_le hn2 hn3
        rw [← div_le_iff₀' hε]
        exact le_max_right _ _

end PlanarDrift
