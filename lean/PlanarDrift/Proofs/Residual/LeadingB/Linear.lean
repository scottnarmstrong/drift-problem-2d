module

public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Lemma 11.9, §11.4: the leading field is a linear functional on fields of class `C²`,
bounded on a fixed ball, and may be applied term by term to a series which converges with two
derivatives. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.LeadingB

variable {S : Scales} {C : ℝ} {ω : Plane → ℝ} {φ ψ ψ' : Plane → Plane} {U : Set Plane} {B B' : ℝ}
  {x : Plane} {ρ : ℝ}

/-! ### The class of tests -/

lemma isCkTest_add {n : ℕ} (h : IsCkTest n 1 U B ψ) (h' : IsCkTest n 1 U B' ψ') :
    IsCkTest n 1 U (B + B') (fun y => ψ y + ψ' y) := by
  refine ⟨h.contDiff.add h'.contDiff, h.compact.add h'.compact,
    (tsupport_add ψ ψ').trans (union_subset h.support h'.support), fun j hj y => ?_⟩
  have h1 := h.bound j hj y
  have h2 := h'.bound j hj y
  rw [one_pow, one_mul] at *
  have e : iteratedFDeriv ℝ j (fun y => ψ y + ψ' y) y =
      iteratedFDeriv ℝ j ψ y + iteratedFDeriv ℝ j ψ' y :=
    iteratedFDeriv_add_apply (h.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
      (h'.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma isCkTest_smul {n : ℕ} (h : IsCkTest n 1 U B ψ) (c : ℝ) :
    IsCkTest n 1 U (|c| * B) (fun y => c • ψ y) := by
  refine ⟨h.contDiff.const_smul c, h.compact.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c ψ)).trans h.support, fun j hj y => ?_⟩
  have h1 := h.bound j hj y
  rw [one_pow, one_mul] at *
  have e : iteratedFDeriv ℝ j (fun y => c • ψ y) y = c • iteratedFDeriv ℝ j ψ y :=
    iteratedFDeriv_const_smul_apply' (h.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

lemma isCkTest_zero {n : ℕ} : IsCkTest n 1 U 0 (fun _ => (0 : Plane)) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_, fun j _ y => ?_⟩
  · have : tsupport (fun _ : Plane => (0 : Plane)) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _
  · have : iteratedFDeriv ℝ j (fun _ : Plane => (0 : Plane)) = 0 := by
      simp
    rw [this]; simp

lemma isCkTest_sum {ι : Type*} {n : ℕ} {u : ι → Plane → Plane} {v : ι → ℝ}
    (h : ∀ m, IsCkTest n 1 U (v m) (u m)) (s : Finset ι) :
    IsCkTest n 1 U (∑ m ∈ s, v m) (fun y => ∑ m ∈ s, u m y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCkTest_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isCkTest_add (h a) ih

/-! ### The functional -/

lemma isCkTest_cellFun' (hω : IsLatticeProfile ω) {K : ℝ}
    (hK : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ K) (h : IsCkTest 2 1 U B ψ) (hh : 0 ≤ S.h)
    (hh1 : S.h ≤ 1) (z : Fin 2 → ℤ) :
    IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (K * B)) (cellFun S ω ψ z) := by
  obtain ⟨h1, h2⟩ := dilate_bound h hh one_pos
  refine isCkTest_cell hω hK h1 z (IsCkTest.nonneg h) fun y _ i hi => (h2 i hi y).trans ?_
  rw [div_one]
  exact mul_le_of_le_one_left (IsCkTest.nonneg h) (pow_le_one₀ hh hh1)

lemma cellFun_eq_zero' (hω : IsLatticeProfile ω) (hh : 0 < S.h)
    (h : IsCkTest 2 1 (Metric.ball x ρ) B ψ) :
    ∀ z ∉ near (S.h⁻¹ • x) (ρ / S.h + 1), cellFun S ω ψ z = fun _ => 0 := fun _ hz =>
  cellFun_eq_zero hω hh h.support hz

lemma leading_add (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h) (hh1 : S.h ≤ 1)
    (h : IsCkTest 2 1 (Metric.ball x ρ) B ψ) (h' : IsCkTest 2 1 (Metric.ball x ρ) B' ψ')
    (b : Drift) :
    S.leading ω b (fun y => ψ y + ψ' y) = S.leading ω b ψ + S.leading ω b ψ' := by
  obtain ⟨K, -, hK⟩ := exists_profile_bound hω
  rw [leading_eq_sum (cellFun_eq_zero' hω hh h), leading_eq_sum (cellFun_eq_zero' hω hh h'),
    leading_eq_sum (cellFun_eq_zero' hω hh (isCkTest_add h h')), ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← F.localInt_add z (isCkTest_cellFun' hω hK h hh.le hh1 z)
    (isCkTest_cellFun' hω hK h' hh.le hh1 z)]
  congr 1
  funext y
  simp only [cellFun, smul_add]

lemma leading_smul (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h) (hh1 : S.h ≤ 1)
    (h : IsCkTest 2 1 (Metric.ball x ρ) B ψ) (c : ℝ) (b : Drift) :
    S.leading ω b (fun y => c • ψ y) = c * S.leading ω b ψ := by
  obtain ⟨K, -, hK⟩ := exists_profile_bound hω
  rw [leading_eq_sum (cellFun_eq_zero' hω hh h),
    leading_eq_sum (cellFun_eq_zero' hω hh (isCkTest_smul h c)), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← F.localInt_smul z (isCkTest_cellFun' hω hK h hh.le hh1 z).contDiff]
  congr 1
  funext y
  simp only [cellFun]
  exact smul_comm _ _ _

lemma leading_zero (S : Scales) (ω : Plane → ℝ) (b : Drift) :
    S.leading ω b (fun _ => 0) = 0 := by
  rw [leading_eq_sum (s := ∅) fun z _ => by funext y; simp [cellFun]]
  simp

lemma leading_sum (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h) (hh1 : S.h ≤ 1)
    {ι : Type*} {u : ι → Plane → Plane} {v : ι → ℝ}
    (h : ∀ m, IsCkTest 2 1 (Metric.ball x ρ) (v m) (u m)) (b : Drift) (s : Finset ι) :
    S.leading ω b (fun y => ∑ m ∈ s, u m y) = ∑ m ∈ s, S.leading ω b (u m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leading_zero S ω b
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [leading_add hω F hh hh1 (h a) (isCkTest_sum h s), ih]

lemma exists_leading_bound (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h)
    (hh1 : S.h ≤ 1) (x : Plane) (ρ : ℝ) (b : Drift) : ∃ M : ℝ, ∀ (ψ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (Metric.ball x ρ) B ψ → |S.leading ω b ψ| ≤ M * B := by
  obtain ⟨K, -, hK⟩ := exists_profile_bound hω
  refine ⟨S.h * ((near (S.h⁻¹ • x) (ρ / S.h + 1)).card * (C * S.δ * (4 * K))), fun ψ B h => ?_⟩
  rw [leading_eq_sum (cellFun_eq_zero' hω hh h), abs_mul, abs_of_pos hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun z _ => F.le z _ _ (isCkTest_cellFun' hω hK h hh.le hh1 z)
      b).trans_eq ?_)) hh.le
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The remainder of a series. -/
private lemma norm_sub_sum_le {ι E : Type*} [NormedAddCommGroup E] {f : ι → E} {a : E}
    {v : ι → ℝ} {V : ℝ} (hf : HasSum f a) (hv : HasSum v V) (h : ∀ m, ‖f m‖ ≤ v m)
    (s : Finset ι) : ‖a - ∑ m ∈ s, f m‖ ≤ V - ∑ m ∈ s, v m := by
  have h1 : HasSum (fun m : {m // m ∉ s} => f m) (a - ∑ m ∈ s, f m) :=
    (s.hasSum_compl_iff).2 (by rwa [sub_add_cancel])
  have h2 : HasSum (fun m : {m // m ∉ s} => v m) (V - ∑ m ∈ s, v m) :=
    (s.hasSum_compl_iff).2 (by rwa [sub_add_cancel])
  exact h1.norm_le_of_bounded h2 fun m => h m

/-- The leading field may be applied to a series term by term. -/
lemma hasSum_leading (hω : IsLatticeProfile ω) (F : LocalFacts S C) (hh : 0 < S.h) (hh1 : S.h ≤ 1)
    {ι : Type*} {u : ι → Plane → Plane} {v : ι → ℝ} (hv : Summable v)
    (h : ∀ m, IsCkTest 2 1 (Metric.ball x ρ) (v m) (u m)) (hφ : IsCkTest 2 1 (Metric.ball x ρ) B φ)
    (hs : ∀ y, HasSum (fun m => u m y) (φ y)) (b : Drift) :
    HasSum (fun m => S.leading ω b (u m)) (S.leading ω b φ) := by
  obtain ⟨M, hM⟩ := exists_leading_bound hω F hh hh1 x ρ b
  have hub (k : ℕ) (m : ι) (y : Plane) (hk : (k : ℕ∞) ≤ 2) :
      ‖iteratedFDeriv ℝ k (u m) y‖ ≤ v m := by
    have := (h m).bound k (by exact_mod_cast hk) y
    rwa [one_pow, one_mul] at this
  have hφe : φ = fun y => ∑' m, u m y := funext fun y => (hs y).tsum_eq.symm
  have hd (k : ℕ) (hk : (k : ℕ∞) ≤ 2) (y : Plane) :
      HasSum (fun m => iteratedFDeriv ℝ k (u m) y) (iteratedFDeriv ℝ k φ y) := by
    have e := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := 2) (f := u) (v := fun _ => v)
      (fun m => (h m).contDiff) (fun _ _ => hv) hub hk y
    rw [← hφe] at e
    rw [e]
    exact (Summable.of_norm_bounded hv fun m => hub k m y hk).hasSum
  have key (s : Finset ι) : IsCkTest 2 1 (Metric.ball x ρ) (∑' m, v m - ∑ m ∈ s, v m)
      (fun y => φ y + (-1 : ℝ) • ∑ m ∈ s, u m y) := by
    have h1 := isCkTest_smul (isCkTest_sum h s) (-1)
    have h2 := isCkTest_add hφ h1
    refine ⟨h2.contDiff, h2.compact, h2.support, fun j hj y => ?_⟩
    have hj' : (j : ℕ∞) ≤ 2 := by exact_mod_cast hj
    rw [one_pow, one_mul]
    have e : iteratedFDeriv ℝ j (fun y => φ y + (-1 : ℝ) • ∑ m ∈ s, u m y) y =
        iteratedFDeriv ℝ j φ y - ∑ m ∈ s, iteratedFDeriv ℝ j (u m) y := by
      have e1 : iteratedFDeriv ℝ j (fun y => φ y + (-1 : ℝ) • ∑ m ∈ s, u m y) y =
          iteratedFDeriv ℝ j φ y + iteratedFDeriv ℝ j (fun y => (-1 : ℝ) • ∑ m ∈ s, u m y) y :=
        iteratedFDeriv_add_apply (hφ.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
          (h1.contDiff.of_le (by exact_mod_cast hj)).contDiffAt
      have e2 : iteratedFDeriv ℝ j (fun y => (-1 : ℝ) • ∑ m ∈ s, u m y) y =
          (-1 : ℝ) • iteratedFDeriv ℝ j (fun y => ∑ m ∈ s, u m y) y :=
        iteratedFDeriv_const_smul_apply'
          ((isCkTest_sum h s).contDiff.of_le (by exact_mod_cast hj)).contDiffAt
      have e3 : iteratedFDeriv ℝ j (fun y => ∑ m ∈ s, u m y) y =
          ∑ m ∈ s, iteratedFDeriv ℝ j (u m) y := by
        exact iteratedFDeriv_fun_sum_apply fun m _ =>
          ((h m).contDiff.of_le (by exact_mod_cast hj)).contDiffAt
      rw [e1, e2, e3, neg_smul, one_smul, sub_eq_add_neg]
    rw [e]
    exact norm_sub_sum_le (hd j hj' y) hv.hasSum (fun m => hub j m y hj') s
  have hL (s : Finset ι) : S.leading ω b φ - ∑ m ∈ s, S.leading ω b (u m) =
      S.leading ω b (fun y => φ y + (-1 : ℝ) • ∑ m ∈ s, u m y) := by
    rw [leading_add hω F hh hh1 hφ (isCkTest_smul (isCkTest_sum h s) (-1)),
      leading_smul hω F hh hh1 (isCkTest_sum h s), leading_sum hω F hh hh1 h]
    ring
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s : Finset ι => M * (∑' m, v m - ∑ m ∈ s, v m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : Finset ι => ∑ m ∈ s, v m) atTop (𝓝 (∑' m, v m)) := hv.hasSum
    simpa using (h1.const_sub (∑' m, v m)).const_mul M
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
  rw [norm_sub_rev, hL s, Real.norm_eq_abs]
  exact hM _ _ (key s)

end PlanarDrift.LeadingB
