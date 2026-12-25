module

public import PlanarDrift.Proofs.Residual.LeadingB.Blocks
public import PlanarDrift.Proofs.Residual.LeadingB.Numbers

/-! `u.CU.bernstein`, §11.4: the size and the variance of the part of the leading field which
belongs to one block, and the number of blocks which matter. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.LeadingB

variable {S : Scales} {C : ℝ} {ω : Plane → ℝ} {φ : Plane → Plane}

/-- `Ξ_Z` of §11.4. -/
@[expose] noncomputable def blockInt (S : Scales) (ω : Plane → ℝ) (φ : Plane → Plane)
    (k : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.h * ∑ z ∈ S.block (corner S k), S.localInt z (cellFun S ω φ z) b

lemma measurable_blockInt (F : LocalFacts S C) {B : ℝ}
    (hc : ∀ z, IsCkTest 2 1 (openSquare (latticePoint z) 4) B (cellFun S ω φ z)) (k : Fin 2 → ℤ) :
    Measurable[Drift.sigma (blockSet S k)] (blockInt S ω φ k) := by
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun z hz => ?_) _
  refine (F.sigmaMeas z _ B (hc z)).mono (Drift.sigma_mono (isOpen_haloAt z).measurableSet
    (isOpen_blockSet k).measurableSet ?_) le_rfl
  exact subset_biUnion_of_mem (u := fun z => S.haloAt z) hz

lemma measurable_localInt (F : LocalFacts S C) (z : Fin 2 → ℤ) {ψ : Plane → Plane} {B : ℝ}
    (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ) : Measurable (S.localInt z ψ) :=
  (F.sigmaMeas z ψ B hψ).mono (Drift.sigma_le (isOpen_haloAt z).measurableSet) le_rfl

/-- A sum over a block. -/
lemma abs_sum_block_le (F : LocalFacts S C) {f : (Fin 2 → ℤ) → Plane → Plane} {B : ℝ}
    (a : Fin 2 → ℤ) (hc : ∀ z ∈ S.block a, IsCkTest 2 1 (openSquare (latticePoint z) 4) B (f z))
    (b : Drift) : |∑ z ∈ S.block a, S.localInt z (f z) b| ≤ (S.n : ℝ) ^ 2 * (C * S.δ * B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z hz =>
    F.le z _ B (hc z hz) b).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_block]

lemma variance_le_sq {X : Drift → ℝ} (hX : Measurable X) {M : ℝ} (hM : ∀ b, |X b| ≤ M) :
    Var[X; S.μ] ≤ M ^ 2 := by
  refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
  have h : ∀ᵐ b ∂S.μ, ‖(X ^ 2) b‖ ≤ M ^ 2 := .of_forall fun b => by
    rw [Pi.pow_apply, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM b) 2
  have := norm_integral_le_of_norm_le_const h
  simpa using (le_abs_self _).trans this

lemma variance_add_le_two {X Y : Drift → ℝ} (hX : MemLp X 2 S.μ) (hY : MemLp Y 2 S.μ) :
    Var[fun b => X b + Y b; S.μ] ≤ 2 * Var[X; S.μ] + 2 * Var[Y; S.μ] := by
  have h1 := variance_add hX hY
  have h2 := variance_sub hX hY
  have h3 := variance_nonneg (X - Y) S.μ
  have e : (fun b => X b + Y b) = X + Y := rfl
  rw [e]
  linarith

lemma localInt_zero_fun (z : Fin 2 → ℤ) (b : Drift) :
    S.localInt z (fun y => ω (y - latticePoint z) • (0 : Plane)) b = 0 := by
  simp only [smul_zero]; exact localInt_zero S z b

/-- Lemma 11.8 for a vector of length at most one. -/
lemma variance_const_le (hω : IsLatticeProfile ω) (F : LocalFacts S C) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hg : 0 < S.g)
    (hvar : ∀ (a : Fin 2 → ℤ) (p : Plane), ‖p‖ = 1 →
      Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] ≤ Cv * S.n ^ 2 * S.g)
    (a : Fin 2 → ℤ) {p : Plane} (hp : ‖p‖ ≤ 1) :
    Var[fun b => ∑ z ∈ S.block a, S.localInt z (fun y => ω (y - latticePoint z) • p) b; S.μ] ≤
      Cv * S.n ^ 2 * S.g := by
  have h0 : 0 ≤ Cv * S.n ^ 2 * S.g := by positivity
  by_cases hp0 : p = 0
  · subst hp0
    simp only [localInt_zero_fun, Finset.sum_const_zero]
    have : Var[fun _ : Drift => (0 : ℝ); S.μ] = 0 := variance_zero S.μ
    rw [this]; exact h0
  have hp1 : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hω2 : ContDiff ℝ 2 ω := by exact_mod_cast contDiff_infty.1 hω.test.contDiff 2
  have e : (fun b => ∑ z ∈ S.block a, S.localInt z (fun y => ω (y - latticePoint z) • p) b) =
      fun b => ‖p‖ * ∑ z ∈ S.block a, S.localCell ω (‖p‖⁻¹ • p) z b := by
    funext b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hc : ContDiff ℝ 2 fun y => ω (y - latticePoint z) • ‖p‖⁻¹ • p :=
      (hω2.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
    rw [Scales.localCell, ← F.localInt_smul z hc]
    congr 1
    funext y
    rw [smul_comm ‖p‖, smul_inv_smul₀ hp1.ne']
  rw [e, variance_const_mul]
  have h1 := hvar a (‖p‖⁻¹ • p) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp1.ne'])
  have h2 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ hp1.le hp
  calc _ ≤ 1 * (Cv * S.n ^ 2 * S.g) := mul_le_mul h2 h1 (variance_nonneg _ _) zero_le_one
    _ = _ := one_mul _

/-- `φ(h·)` minus its value at the corner of the block, near the block, §11.4. -/
lemma sub_corner_le {t : ℝ} {U : Set Plane} (hφ : IsCkTest 4 t U 1 φ) (hh : 0 ≤ S.h) (ht : 0 < t)
    (hht : S.h ≤ t) (hn : 1 ≤ S.n) {k z : Fin 2 → ℤ} (hz : z ∈ S.block (corner S k)) {y : Plane}
    (hy : y ∈ openSquare (latticePoint z) 2) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i
      (fun y => φ (S.h • y) - φ (S.h • latticePoint (corner S k))) y‖ ≤ 4 * S.n * (S.h / t) := by
  obtain ⟨h1, h2⟩ := dilate_bound (S := S) hφ hh ht
  have hn1 : (1 : ℝ) ≤ S.n := by exact_mod_cast hn
  have hu : 0 ≤ S.h / t := by positivity
  have hu1 : S.h / t ≤ 1 := (div_le_one ht).2 hht
  have h1' : ContDiff ℝ 1 (fun y => φ (S.h • y)) := h1.of_le (by norm_num)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero]
    have h3 : ‖φ (S.h • y) - φ (S.h • latticePoint (corner S k))‖ ≤
        S.h / t * ‖y - latticePoint (corner S k)‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun v _ => h1'.differentiable one_ne_zero v)
        (fun v _ => by
          have := h2 1 (by norm_num) v
          rwa [norm_iteratedFDeriv_one, pow_one, mul_one] at this)
        (mem_univ _) (mem_univ _)
    have h4 : ‖y - latticePoint (corner S k)‖ ≤ 4 * S.n := by
      have a (j : Fin 2) : |(y - latticePoint (corner S k)) j| ≤ 2 * S.n := by
        have b1 := hy j
        have b2 := mem_block_corner.1 hz j
        have b3 : (0 : ℝ) ≤ (z j : ℝ) - (corner S k j : ℝ) ∧
            (z j : ℝ) - (corner S k j : ℝ) ≤ S.n := by
          constructor
          · have : ((S.n * k j : ℤ) : ℝ) ≤ z j := by exact_mod_cast b2.1
            simp only [corner]; linarith
          · have : (z j : ℝ) ≤ ((S.n * k j + S.n : ℤ) : ℝ) := by exact_mod_cast b2.2.le
            push_cast at this
            simp only [corner]; push_cast; linarith
        have e : (y - latticePoint (corner S k)) j = (y j - latticePoint z j) +
            ((z j : ℝ) - (corner S k j : ℝ)) := by simp [latticePoint]
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg b3.1]
        linarith
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
      simp only [Real.norm_eq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (a 0) 2
      have := pow_le_pow_left₀ (abs_nonneg _) (a 1) 2
      nlinarith
    calc _ ≤ S.h / t * (4 * S.n) := h3.trans (by gcongr)
      _ = _ := by ring
  · have e : iteratedFDeriv ℝ i
        (fun y => φ (S.h • y) - φ (S.h • latticePoint (corner S k))) y =
        iteratedFDeriv ℝ i (fun y => φ (S.h • y)) y := by
      have h3 : ContDiff ℝ i (fun y => φ (S.h • y)) := h1.of_le (by exact_mod_cast by omega)
      rw [show (fun y => φ (S.h • y) - φ (S.h • latticePoint (corner S k))) =
        (fun y => φ (S.h • y)) - fun _ => φ (S.h • latticePoint (corner S k)) from rfl,
        iteratedFDeriv_sub_apply h3.contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne hi0.ne']
      simp
    rw [e]
    refine (h2 i (by omega) y).trans ?_
    rw [mul_one]
    calc (S.h / t) ^ i ≤ S.h / t := pow_le_of_le_one hu hu1 hi0.ne'
      _ = 1 * (S.h / t) := (one_mul _).symm
      _ ≤ _ := by gcongr; linarith

/-- The variance of a block, §11.4. -/
lemma variance_blockInt_le (hω : IsLatticeProfile ω) {Kω : ℝ}
    (hKb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i ω x‖ ≤ Kω) (F : LocalFacts S C) {Cv : ℝ}
    (hCv : 0 ≤ Cv) (hg : 0 < S.g)
    (hvar : ∀ (a : Fin 2 → ℤ) (p : Plane), ‖p‖ = 1 →
      Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] ≤ Cv * S.n ^ 2 * S.g)
    {t : ℝ} {U : Set Plane} (hφ : IsCkTest 4 t U 1 φ) (hh : 0 ≤ S.h) (ht : 0 < t)
    (hht : S.h ≤ t) (hn : 1 ≤ S.n) (k : Fin 2 → ℤ) :
    Var[blockInt S ω φ k; S.μ] ≤ S.h ^ 2 * (2 * ((S.n : ℝ) ^ 2 * (C * S.δ *
      (4 * (Kω * (4 * S.n * (S.h / t)))))) ^ 2 + 2 * (Cv * S.n ^ 2 * S.g)) := by
  set p := φ (S.h • latticePoint (corner S k)) with hp
  set f : Plane → Plane := fun y => φ (S.h • y) - p with hf
  have hφh : ContDiff ℝ 2 (fun y => φ (S.h • y)) :=
    (dilate_bound (S := S) hφ hh ht).1.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hφh.sub contDiff_const
  have hB : 0 ≤ 4 * S.n * (S.h / t) := by positivity
  have hc1 : ∀ z ∈ S.block (corner S k), IsCkTest 2 1 (openSquare (latticePoint z) 4)
      (4 * (Kω * (4 * S.n * (S.h / t)))) (fun y => ω (y - latticePoint z) • f y) := fun z hz =>
    isCkTest_cell hω hKb hf2 z hB fun y hy i hi => sub_corner_le hφ hh ht hht hn hz hy hi
  have hp1 : ‖p‖ ≤ 1 := by
    have := hφ.bound 0 (Nat.zero_le _) (S.h • latticePoint (corner S k))
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  have hc2 : ∀ z, IsCkTest 2 1 (openSquare (latticePoint z) 4) (4 * (Kω * 1))
      (fun y => ω (y - latticePoint z) • p) := fun z =>
    isCkTest_cell hω hKb contDiff_const z zero_le_one fun y _ i _ => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [norm_iteratedFDeriv_zero]; exact hp1
      · rw [iteratedFDeriv_const_of_ne hi0.ne']; simp
  set X : Drift → ℝ := fun b => ∑ z ∈ S.block (corner S k),
    S.localInt z (fun y => ω (y - latticePoint z) • f y) b with hX
  set Y : Drift → ℝ := fun b => ∑ z ∈ S.block (corner S k),
    S.localInt z (fun y => ω (y - latticePoint z) • p) b with hY
  have mX : Measurable X := Finset.measurable_fun_sum _ fun z hz =>
    measurable_localInt F z (hc1 z hz)
  have mY : Measurable Y := Finset.measurable_fun_sum _ fun z _ => measurable_localInt F z (hc2 z)
  have bX := abs_sum_block_le F (corner S k) hc1
  have bY := abs_sum_block_le F (corner S k) fun z _ => hc2 z
  have e : blockInt S ω φ k = fun b => S.h * (X b + Y b) := by
    funext b
    simp only [blockInt, hX, hY]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← F.localInt_add z (hc1 z hz) (hc2 z)]
    congr 1
    funext y
    simp only [cellFun, hf]
    rw [← smul_add, sub_add_cancel]
  rw [e, variance_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (variance_add_le_two (MemLp.of_bound mX.aestronglyMeasurable _ (.of_forall bX))
    (MemLp.of_bound mY.aestronglyMeasurable _ (.of_forall bY))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (variance_le_sq mX bX) two_pos.le)
    (mul_le_mul_of_nonneg_left (variance_const_le hω F hCv hg hvar _ hp1) two_pos.le)

end PlanarDrift.LeadingB
