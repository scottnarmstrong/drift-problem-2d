module

public import PlanarDrift.Proofs.Residual.LeadingB.Linear
public import PlanarDrift.Proofs.Residual.LeadingB.GaussSum
public import PlanarDrift.Statements.Bg.ProbTests

/-! Lemma 11.9, §11.4: the countable family of test fields, and the bound of the leading field
on all tests of one length by its values on this family (`Bg.TestExpansion`). -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.LeadingB

variable {S : Scales} {C : ℝ} {ω : Plane → ℝ} {x x' : Plane} {t : ℝ}

lemma norm_vec (i : Fin 2) : ‖unit i‖ = 1 := by simp [unit]

/-- The field `f((·-x')/t) e_i`. -/
@[expose] noncomputable def tst (f : Plane → ℝ) (t : ℝ) (x' : Plane) (i : Fin 2) (y : Plane) :
    Plane := f (t⁻¹ • (y - x')) • unit i

private lemma norm_iter_smul_unit {n : ℕ} {f : Plane → ℝ} (hf : ContDiff ℝ n f) (i : Fin 2) {j : ℕ}
    (hj : j ≤ n) (y : Plane) : ‖iteratedFDeriv ℝ j (fun y => f y • unit i) y‖ ≤
      ‖iteratedFDeriv ℝ j f y‖ := by
  have h := (ContinuousLinearMap.toSpanSingleton ℝ (unit i)).norm_iteratedFDeriv_comp_left
    (hf.contDiffAt (x := y)) (n := j) (by exact_mod_cast hj)
  rw [ContinuousLinearMap.norm_toSpanSingleton, norm_vec, one_mul] at h
  exact h

/-- The members of the family are of the class of (11.12). -/
lemma isCkTest_tst {f : Plane → ℝ} (hf : ContDiff ℝ 4 f) (hs : tsupport f ⊆ Metric.ball 0 2)
    {M : ℝ} (hM : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ M) (ht : 0 < t) (x' : Plane)
    (i : Fin 2) : IsCkTest 4 t (Metric.ball x' (2 * t)) M (tst f t x' i) := by
  have hsub : tsupport (tst f t x' i) ⊆ Metric.ball x' (2 * t) := by
    have hg : Continuous fun y : Plane => t⁻¹ • (y - x') := by fun_prop
    refine (tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset_preimage f hg).trans fun y hy => ?_)
    have h1 := hs hy
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at h1
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have h1 : ContDiff ℝ 4 fun y => f y • unit i := hf.smul contDiff_const
  refine ⟨h1.comp (g := fun y => f y • unit i) (f := fun y : Plane => t⁻¹ • (y - x'))
    (by fun_prop),
    (isCompact_closedBall x' (2 * t)).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans Metric.ball_subset_closedBall), hsub, fun j hj y => ?_⟩
  have e : iteratedFDeriv ℝ j (tst f t x' i) y =
      iteratedFDeriv ℝ j (fun y => f (t⁻¹ • y) • unit i) (y - x') :=
    iteratedFDeriv_comp_sub (f := fun y => f (t⁻¹ • y) • unit i) j x' y
  rw [e, norm_iteratedFDeriv_dilate (φ := fun y => f y • unit i) (n := 4) h1
    (inv_nonneg.2 ht.le) hj,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  exact (norm_iter_smul_unit hf i hj _).trans (hM j hj _)

lemma isCkTest_two {φ : Plane → Plane} {U : Set Plane} {B : ℝ} (h : IsCkTest 4 t U B φ)
    (ht : 0 < t) (ht1 : t ≤ 1) : IsCkTest 2 1 U (t⁻¹ ^ 2 * B) φ := by
  refine ⟨h.contDiff.of_le (by norm_num), h.compact, h.support, fun j hj y => ?_⟩
  have h1 := h.bound j (by omega) y
  rw [one_pow, one_mul]
  have h2 : ‖iteratedFDeriv ℝ j φ y‖ ≤ t⁻¹ ^ j * B := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact h1
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (IsCkTest.nonneg h))
  exact pow_le_pow_right₀ ((one_le_inv₀ ht).2 ht1) hj

/-- The components of a test field. -/
lemma test_component {φ : Plane → Plane} (h : IsTestAt t x φ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : ‖x - x'‖ ≤ t / 4) (i : Fin 2) :
    (ContDiff ℝ (⊤ : ℕ∞) (fun y => φ y i) ∧ tsupport (fun y => φ y i) ⊆ Metric.ball x t ∧
      ∀ j ≤ 10, ∀ y, t ^ j * ‖iteratedFDeriv ℝ j (fun y => φ y i) y‖ ≤ 1) ∧
    IsCkTest 2 1 (Metric.ball x' (2 * t)) (t⁻¹ ^ 2 * 1) (fun y => φ y i • unit i) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ y i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp h.contDiff
  have h2 : tsupport (fun y => φ y i) ⊆ Metric.ball x t := by
    refine (closure_mono fun y hy => ?_).trans h.support
    intro h0
    exact hy (by simp [h0])
  have h3 : ∀ j ≤ 10, ∀ y, t ^ j * ‖iteratedFDeriv ℝ j (fun y => φ y i) y‖ ≤ 1 := by
    intro j hj y
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.bound j hj y)
    have h4 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
      (h.contDiff.contDiffAt (x := y)) (n := j) (by exact_mod_cast le_top)
    have h5 : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact PiLp.norm_apply_le y i
    exact h4.trans (mul_le_of_le_one_left (norm_nonneg _) h5)
  have hf4 : ContDiff ℝ 4 fun y => φ y i := by exact_mod_cast contDiff_infty.1 h1 4
  have hsub : tsupport (fun y => φ y i • unit i) ⊆ Metric.ball x' (2 * t) := by
    refine (tsupport_smul_subset_left _ _).trans (h2.trans fun y hy => ?_)
    rw [Metric.mem_ball, dist_eq_norm] at *
    calc ‖y - x'‖ = ‖(y - x) + (x - x')‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  refine ⟨⟨h1, h2, h3⟩, isCkTest_two ⟨hf4.smul contDiff_const,
    (isCompact_closedBall x' (2 * t)).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans Metric.ball_subset_closedBall), hsub, fun j hj y => ?_⟩ ht ht1⟩
  exact (mul_le_mul_of_nonneg_left (norm_iter_smul_unit (n := 4) hf4 i hj y) (by positivity)).trans
    (h3 j (by omega) y)

/-- `Bg.TestExpansion` with a constant which is at least one. -/
structure Expansion (D : ℝ) (e : (Fin 2 → ℤ) × Bool → Plane → ℝ) : Prop where
  one_le : 1 ≤ D
  contDiff : ∀ m, ContDiff ℝ 4 (e m)
  support : ∀ m, tsupport (e m) ⊆ Metric.ball 0 2
  bound : ∀ m, ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j (e m) y‖ ≤ D * (1 + ‖latticePoint m.1‖) ^ 4
  expand : ∀ (t : ℝ) (x x' : Plane) (φ : Plane → ℝ), 0 < t → ‖x - x'‖ ≤ t / 4 →
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Metric.ball x t →
    (∀ j ≤ 10, ∀ y, t ^ j * ‖iteratedFDeriv ℝ j φ y‖ ≤ 1) →
    ∃ c : (Fin 2 → ℤ) × Bool → ℝ, (∀ m, |c m| ≤ D / (1 + ‖latticePoint m.1‖) ^ 10) ∧
      ∀ y, HasSum (fun m => c m * e m (t⁻¹ • (y - x'))) (φ y)

lemma exists_expansion (h : Bg.TestExpansion.Stmt) : ∃ D e, Expansion D e := by
  obtain ⟨C, e, h1, h2⟩ := h
  refine ⟨max C 1, e, le_max_right _ _, fun m => by exact_mod_cast contDiff_infty.1 (h1 m).1 4,
    fun m => (h1 m).2.1,
    fun m j hj y => ((h1 m).2.2 j hj y).trans (by gcongr; exact le_max_left _ _),
    fun t x x' φ a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨c, h3, h4⟩ := h2 t x x' φ a1 a2 a3 a4 a5
  exact ⟨c, fun m => (h3 m).trans (by gcongr; exact le_max_left _ _), h4⟩

/-- The normalized test field. -/
@[expose] noncomputable def nrm (D : ℝ) (e : (Fin 2 → ℤ) × Bool → Plane → ℝ)
    (m : (Fin 2 → ℤ) × Bool) (y : Plane) : ℝ := (D * (1 + ‖latticePoint m.1‖) ^ 4)⁻¹ * e m y

variable {D : ℝ} {e : (Fin 2 → ℤ) × Bool → Plane → ℝ}

lemma Expansion.isCkTest (E : Expansion D e) (m : (Fin 2 → ℤ) × Bool) (ht : 0 < t) (x' : Plane)
    (i : Fin 2) : IsCkTest 4 t (Metric.ball x' (2 * t)) 1 (tst (nrm D e m) t x' i) := by
  have hD : 0 < D := by linarith [E.one_le]
  refine isCkTest_tst (contDiff_const.mul (E.contDiff m)) ((tsupport_mul_subset_right).trans
    (E.support m)) (fun j hj y => ?_) ht x' i
  have h1 : iteratedFDeriv ℝ j (nrm D e m) y =
      (D * (1 + ‖latticePoint m.1‖) ^ 4)⁻¹ • iteratedFDeriv ℝ j (e m) y :=
    iteratedFDeriv_const_smul_apply (a := (D * (1 + ‖latticePoint m.1‖) ^ 4)⁻¹) (f := e m)
      ((E.contDiff m).of_le (by exact_mod_cast hj)).contDiffAt
  change ‖iteratedFDeriv ℝ j (nrm D e m) y‖ ≤ 1
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  exact E.bound m j hj y

/-- One component of a test field, §11.4. -/
private lemma leading_component_le (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h)
    (hh1 : S.h ≤ 1) (E : Expansion D e) (ht : 0 < t) (ht1 : t ≤ 1) (hx : ‖x - x'‖ ≤ t / 4)
    {φ : Plane → Plane} (hφ : IsTestAt t x φ) (b : Drift) {L Y : ℝ} (hL : 0 ≤ L) (hY : 1 ≤ Y)
    (i : Fin 2) (hb : ∀ m, |S.leading ω b (tst (nrm D e m) t x' i)| ≤
      L * (Y + ‖latticePoint m.1‖)) :
    |S.leading ω b (fun y => φ y i • unit i)| ≤
      D ^ 2 * L * Y * ∑' m : (Fin 2 → ℤ) × Bool, ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹ := by
  have hD : 0 < D := by linarith [E.one_le]
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := test_component hφ ht ht1 hx i
  obtain ⟨c, hc, hs⟩ := E.expand t x x' _ ht hx h1 h2 h3
  set a : (Fin 2 → ℤ) × Bool → ℝ := fun m => ‖latticePoint m.1‖ with ha
  have ha0 (m) : 0 ≤ a m := norm_nonneg _
  set k : (Fin 2 → ℤ) × Bool → ℝ := fun m => c m * (D * (1 + a m) ^ 4) with hk
  have hk1 (m) : |k m| ≤ D ^ 2 * ((1 + a m) ^ 6)⁻¹ := by
    have h0 := ha0 m
    rw [hk]
    simp only
    rw [abs_mul, abs_of_pos (by positivity : 0 < D * (1 + a m) ^ 4)]
    calc _ ≤ D / (1 + a m) ^ 10 * (D * (1 + a m) ^ 4) := by gcongr; exact hc m
      _ = _ := by field_simp
  have hk2 (m) : |k m| ≤ D ^ 2 * ((1 + a m) ^ 5)⁻¹ := by
    refine (hk1 m).trans ?_
    have h0 := ha0 m
    gcongr
    · linarith
    · norm_num
  have ht2 (m) := isCkTest_two (E.isCkTest m ht x' i) ht ht1
  have hu (m) := isCkTest_smul (ht2 m) (k m)
  have hsum : HasSum (fun m => S.leading ω b (fun y => k m • tst (nrm D e m) t x' i y))
      (S.leading ω b (fun y => φ y i • unit i)) := by
    refine hasSum_leading hω F hh hh1 (v := fun m => |k m| * (t⁻¹ ^ 2 * 1)) ?_ hu h4 (fun y => ?_) b
    · exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hk2
        (summable_five.mul_left _)).mul_right _
    · refine ((hs y).smul_const (unit i)).congr_fun fun m => ?_
      have h0 := ha0 m
      simp only [tst, nrm, hk, ha, smul_smul] at *
      congr 1
      field_simp
  rw [← Real.norm_eq_abs]
  refine hsum.norm_le_of_bounded (summable_five.hasSum.mul_left _) fun m => ?_
  rw [leading_smul hω F hh hh1 (ht2 m), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 := ha0 m
  calc _ ≤ D ^ 2 * ((1 + a m) ^ 6)⁻¹ * (L * (Y * (1 + a m))) := by
        refine mul_le_mul (hk1 m) ((hb m).trans ?_) (abs_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hL
        nlinarith [mul_nonneg (by linarith : 0 ≤ Y - 1) h0]
    _ = _ := by simp only [ha]; field_simp

/-- The bound for all test fields at the point `x`, §11.4. -/
lemma leading_test_le (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h)
    (hh1 : S.h ≤ 1) (E : Expansion D e) (ht : 0 < t) (ht1 : t ≤ 1) (hx : ‖x - x'‖ ≤ t / 4)
    {φ : Plane → Plane} (hφ : IsTestAt t x φ) (b : Drift) {L Y : ℝ} (hL : 0 ≤ L) (hY : 1 ≤ Y)
    (hb : ∀ m i, |S.leading ω b (tst (nrm D e m) t x' i)| ≤ L * (Y + ‖latticePoint m.1‖)) :
    |S.leading ω b φ| ≤
      2 * (D ^ 2 * L * Y * ∑' m : (Fin 2 → ℤ) × Bool, ((1 + ‖latticePoint m.1‖) ^ 5)⁻¹) := by
  have h0 := (test_component hφ ht ht1 hx 0).2
  have h1 := (test_component hφ ht ht1 hx 1).2
  have e1 : φ = fun y => φ y 0 • unit 0 + φ y 1 • unit 1 := by
    funext y
    ext i
    fin_cases i <;> simp [unit]
  rw [e1, leading_add hω F hh hh1 h0 h1, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (leading_component_le hω F hh hh1 E ht ht1 hx hφ b hL hY 0 fun m => hb m 0)
    (leading_component_le hω F hh hh1 E ht ht1 hx hφ b hL hY 1 fun m => hb m 1))

/-- The nearest point of `(t/4) ℤ²`. -/
lemma exists_grid_point (ht : 0 < t) (x : Plane) :
    ∃ k : Fin 2 → ℤ, ‖x - (t / 4) • latticePoint k‖ ≤ t / 4 := by
  refine ⟨fun i => round (x i / (t / 4)), ?_⟩
  have h (i : Fin 2) : |x i - t / 4 * (round (x i / (t / 4)) : ℝ)| ≤ t / 8 := by
    have h1 := abs_sub_round (x i / (t / 4))
    have e : x i - t / 4 * (round (x i / (t / 4)) : ℝ) =
        t / 4 * (x i / (t / 4) - round (x i / (t / 4))) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ t / 4 * (1 / 2) := by gcongr
      _ = _ := by ring
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  simp only [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, latticePoint, smul_eq_mul] at *
  nlinarith

end PlanarDrift.LeadingB
