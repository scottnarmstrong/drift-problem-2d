module

public import PlanarDrift.Proofs.Flow.FreeSum.Periodize
public import PlanarDrift.Proofs.Flow.Bonds.Reflect
public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition

/-! The passage from a period to the square `U_0`, for `Flow.FreeSum.Stmt` (§7.3): a periodic
function which is a datum in the square of side three is a datum in `U_0`, with the loss of a power
of `ℓ`. The function is a finite sum of translates of its product with the window. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FreeSum

open FlowBonds

/-! ### Functions of sums -/

theorem fn_sum {ι : Type*} {l : ℝ} (s : Finset ι) (w : ι → LocalSpace l) :
    (∑ i ∈ s, w i).fn =ᵐ[volume] fun y => ∑ i ∈ s, (w i).fn y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := fn_smul (l := l) 0 0
    rw [zero_smul] at h
    filter_upwards [h] with y hy
    rw [Finset.sum_empty, hy, zero_mul, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [fn_add (w i) (∑ i ∈ s, w i), ih] with y h1 h2
    rw [h1, h2, Finset.sum_insert hi]

/-- The function of a convergent series, if the series of the functions converges almost
everywhere. -/
theorem fn_of_hasSum {ι : Type*} [Countable ι] {l : ℝ} {w : ι → LocalSpace l} {W : LocalSpace l}
    (h : HasSum w W) {g : Plane → ℝ}
    (hg : ∀ᵐ y, y ∈ openSquare 0 l → HasSum (fun i => (w i).fn y) (g y)) :
    ∀ᵐ y, y ∈ openSquare 0 l → W.fn y = g y := by
  have h1 : Tendsto (fun s : Finset ι => LocalSpace.toLp l (∑ i ∈ s, w i)) atTop
      (𝓝 (LocalSpace.toLp l W)) := ((LocalSpace.toLp l).continuous.tendsto W).comp h
  obtain ⟨ns, h2, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae'
  have h4 := (ae_restrict_iff' (measurableSet_square 0 l)).1 (ae_restrict_of_square h3)
  filter_upwards [h4, hg, ae_all_iff.2 fun n => fn_sum (ns n) w] with y h5 h6 h7 hy
  have h8 := (h6 hy).comp h2
  refine tendsto_nhds_unique ?_ h8
  have e : ∀ v : LocalSpace l, v.fn y = LocalSpace.toLp l v y := fun v => by
    simp [LocalSpace.fn, hy]
  rw [e]
  refine (h5 hy).congr fun n => ?_
  rw [← e, h7]
  rfl

/-! ### The translates of a source -/

/-- The points of `ℤ²` whose cells meet `U_0`. -/
def box (ℓ : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(ℓ : ℤ)) ℓ

theorem source_shift_eq_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (u : SourceSpace) {y : Plane}
    (hy : y ∈ openSquare 0 (ℓ : ℝ)) {k : Fin 2 → ℤ} (hk : k ∉ box ℓ) :
    u.fn (y + latticePoint k) = 0 := by
  refine source_outside u fun h => hk ?_
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 := abs_lt.1 (h i)
  have h2 := abs_lt.1 (hy i)
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, latticePoint] at h1 h2
  constructor
  · have : (-(ℓ : ℝ)) ≤ k i := by linarith [h1.1, h2.2]
    exact_mod_cast this
  · have : (k i : ℝ) ≤ ℓ := by linarith [h1.2, h2.1]
    exact_mod_cast this

theorem card_box_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : ((box ℓ).card : ℝ) ≤ 9 * (ℓ : ℝ) ^ 2 := by
  have h1 : (box ℓ).card = (2 * ℓ + 1) ^ 2 := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [h1]; push_cast; nlinarith

theorem abs_le_of_mem_box {ℓ : ℕ} {k : Fin 2 → ℤ} (hk : k ∈ box ℓ) (i : Fin 2) :
    |(k i : ℝ)| ≤ ℓ := by
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
  exact abs_le.2 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- The sums of the translates of a source, also with the factor `k_i`, as operators. -/
theorem exists_box (hM : Flow.SpaceMaps.Stmt) : ∃ C : ℕ, ∀ ℓ : ℕ, 3 ≤ ℓ →
    ∃ (A : SourceSpace →L[ℝ] LocalSpace ℓ) (A₁ : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ),
      ‖A‖ ≤ C * (ℓ : ℝ) ^ C ∧ (∀ i, ‖A₁ i‖ ≤ C * (ℓ : ℝ) ^ C) ∧
      ∀ u : SourceSpace, ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
        HasSum (fun k => u.fn (y + latticePoint k)) ((A u).fn y) ∧
        ∀ i, HasSum (fun k : Fin 2 → ℤ => (k i : ℝ) * u.fn (y + latticePoint k))
          ((A₁ i u).fn y) := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨9 * C + 3, fun ℓ hℓ => ?_⟩
  choose J hJ hJf using (hC ℓ hℓ).1
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have e : ∀ c : Fin 2 → ℤ, ∀ s : ℝ, |s| ≤ ℓ → ‖s • J c‖ ≤ ℓ * (C * (ℓ : ℝ) ^ C) := by
    intro c s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs (hJ c) (norm_nonneg _) (by positivity)
  have key : ∀ a : (Fin 2 → ℤ) → ℝ, (∀ k ∈ box ℓ, |a k| ≤ ℓ) →
      ‖∑ k ∈ box ℓ, a k • J k‖ ≤ ((9 * C + 3 : ℕ) : ℝ) * (ℓ : ℝ) ^ (9 * C + 3) := by
    intro a ha
    calc _ ≤ ∑ k ∈ box ℓ, ℓ * (C * (ℓ : ℝ) ^ C) :=
          norm_sum_le_of_le _ fun k hk => e k _ (ha k hk)
      _ = (box ℓ).card * (ℓ * (C * (ℓ : ℝ) ^ C)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (ℓ : ℝ) ^ 2 * (ℓ * (C * (ℓ : ℝ) ^ C)) := by gcongr; exact card_box_le hℓ
      _ = 9 * C * (ℓ : ℝ) ^ (C + 3) := by ring
      _ ≤ _ := by
          gcongr
          · push_cast; linarith
          · omega
  have fnk : ∀ (a : (Fin 2 → ℤ) → ℝ) (u : SourceSpace), ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      HasSum (fun k => a k * u.fn (y + latticePoint k)) (((∑ k ∈ box ℓ, a k • J k) u).fn y) := by
    intro a u
    have e1 : (∑ k ∈ box ℓ, a k • J k) u = ∑ k ∈ box ℓ, a k • J k u := by
      simp
    rw [e1]
    filter_upwards [fn_sum (box ℓ) fun k => a k • J k u,
      ae_all_iff.2 fun k => fn_smul (a k) (J k u),
      ae_all_iff.2 fun k => (ae_restrict_iff' (measurableSet_square 0 _)).1 (hJf k u)]
      with y q1 q2 q3 hy
    rw [q1, Finset.sum_congr rfl fun k _ => (q2 k).trans (by rw [q3 k hy])]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by
      rw [source_shift_eq_zero hℓ u hy hk, mul_zero]
  refine ⟨∑ k ∈ box ℓ, (1 : ℝ) • J k, fun i => ∑ k ∈ box ℓ, (k i : ℝ) • J k,
    key _ fun k _ => by rwa [abs_one], fun i => key _ fun k hk => abs_le_of_mem_box hk i,
    fun u => ?_⟩
  filter_upwards [fnk (fun _ => 1) u, ae_all_iff.2 fun i => fnk (fun k => (k i : ℝ)) u]
    with y q1 q2 hy
  exact ⟨by simpa only [one_mul] using q1 hy, fun i => q2 i hy⟩

/-! ### Multiplication by the window -/

theorem exists_mult (hM : Flow.SpaceMaps.Stmt) {χ : Plane → ℝ} (hχ : IsTest (openSquare 0 2) χ) :
    ∃ M : LocalSpace 3 →L[ℝ] SourceSpace, ∀ w, (M w).fn =ᵐ[volume] fun y => χ y * w.fn y := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨B, hB⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.compact
  obtain ⟨B', hB'⟩ := (hχ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ.compact.fderiv (𝕜 := ℝ))
  have h := (hC 3 le_rfl).2.1 χ (max B B') (hχ.contDiff.of_le (by exact_mod_cast le_top))
    hχ.support fun x => ⟨(hB x).trans (le_max_left _ _), (hB' x).trans (le_max_right _ _)⟩
  have e : ∀ r : ℝ, r = 3 → (∃ M : LocalSpace r →L[ℝ] SourceSpace,
      ∀ w, (M w).fn =ᵐ[volume] fun y => χ y * w.fn y) →
      ∃ M : LocalSpace 3 →L[ℝ] SourceSpace, ∀ w, (M w).fn =ᵐ[volume] fun y => χ y * w.fn y := by
    rintro r rfl h; exact h
  exact e _ (by norm_num) (h.imp fun M hM => hM.2)

theorem exists_isWindow : ∃ ω : Plane → ℝ, IsWindow ω := by
  obtain ⟨ω, h1, h2, h3, h4⟩ := Bg.LatticePartition.proof
  exact ⟨ω, h1, h2, h3, h4⟩

theorem isTest_coord_mul {ω : Plane → ℝ} (h : IsTest (openSquare 0 2) ω) (i : Fin 2) :
    IsTest (openSquare 0 2) fun x => x i * ω x where
  contDiff := (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => x i).mul h.contDiff
  compact := h.compact.mul_left
  support := (tsupport_mul_subset_right (f := fun x : Plane => x i)).trans h.support

/-- A periodic function `P`, given by the datum `X` in the square of side three, as a datum in
`U_0`, and the product `y_i P`. -/
theorem exists_extension (hM : Flow.SpaceMaps.Stmt) : ∃ C : ℕ, ∀ ℓ : ℕ, 3 ≤ ℓ →
    ∃ (B : LocalSpace 3 →L[ℝ] LocalSpace ℓ) (B₁ : Fin 2 → LocalSpace 3 →L[ℝ] LocalSpace ℓ),
      ‖B‖ ≤ C * (ℓ : ℝ) ^ C ∧ (∀ i, ‖B₁ i‖ ≤ C * (ℓ : ℝ) ^ C) ∧
      ∀ (X : LocalSpace 3) (Q : Plane → ℝ), (∀ y (k : Fin 2 → ℤ), Q (y + latticePoint k) = Q y) →
        (∀ᵐ x, x ∈ openSquare 0 3 → X.fn x = Q x) → ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
          (B X).fn y = Q y ∧ ∀ i, (B₁ i X).fn y = y i * Q y := by
  obtain ⟨C, hC⟩ := exists_box hM
  obtain ⟨ω, hω⟩ := exists_isWindow
  obtain ⟨M, hMω⟩ := exists_mult hM hω.test
  choose M₁ hM₁ using fun i => exists_mult hM (isTest_coord_mul hω.test i)
  obtain ⟨N, hN⟩ := exists_nat_ge (‖M₁ 0‖ + ‖M₁ 1‖ + ‖M‖)
  have n0 := norm_nonneg M
  have n1 := norm_nonneg (M₁ 0)
  have n2 := norm_nonneg (M₁ 1)
  have hN1 : ∀ i, ‖M₁ i‖ + ‖M‖ ≤ N := fun i => by
    fin_cases i
    · change ‖M₁ 0‖ + ‖M‖ ≤ N; linarith
    · change ‖M₁ 1‖ + ‖M‖ ≤ N; linarith
  refine ⟨C * N + C, fun ℓ hℓ => ?_⟩
  obtain ⟨A, A₁, hA, hA₁, hf⟩ := hC ℓ hℓ
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have fin : (C * (ℓ : ℝ) ^ C) * N ≤ ((C * N + C : ℕ) : ℝ) * (ℓ : ℝ) ^ (C * N + C) := by
    calc _ = (C * N : ℝ) * (ℓ : ℝ) ^ C := by ring
      _ ≤ _ := by
        gcongr
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
        · omega
  have c0 : 0 ≤ (C : ℝ) * (ℓ : ℝ) ^ C := by positivity
  refine ⟨A.comp M, fun i => A.comp (M₁ i) - (A₁ i).comp M, ?_, fun i => ?_,
    fun X Q hQ hX => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ fin)
    exact mul_le_mul hA (by linarith) n0 c0
  · refine (norm_sub_le _ _).trans (le_trans (add_le_add
      (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)) ?_)
    calc _ ≤ C * (ℓ : ℝ) ^ C * ‖M₁ i‖ + C * (ℓ : ℝ) ^ C * ‖M‖ := by
          gcongr
          exact hA₁ i
      _ = C * (ℓ : ℝ) ^ C * (‖M₁ i‖ + ‖M‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hN1 i) c0).trans fin
  · have g1 : (M X).fn =ᵐ[volume] fun y => ω y * Q y := by
      filter_upwards [hMω X, hX] with y q1 q2
      rw [q1]
      by_cases hy : y ∈ openSquare 0 3
      · rw [q2 hy]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hy fun i =>
          (hω.test.support h i).trans (by norm_num), zero_mul, zero_mul]
    have g2 : ∀ i, (M₁ i X).fn =ᵐ[volume] fun y => y i * (ω y * Q y) := fun i => by
      filter_upwards [hM₁ i X, hMω X, g1] with y q1 q2 q3
      rw [q1, ← q3, q2]; ring
    filter_upwards [hf (M X), ae_all_iff.2 fun i => hf (M₁ i X), ae_shift g1,
      ae_all_iff.2 fun i => ae_shift (g2 i),
      ae_all_iff.2 fun i => FlowBonds.fn_add (A (M₁ i X)) ((-1 : ℝ) • A₁ i (M X)),
      ae_all_iff.2 fun i => FlowBonds.fn_smul (-1) (A₁ i (M X))] with y q1 q2 q3 q4 q5 q6 hy
    have hw : HasSum (fun k => ω (y + latticePoint k) * Q y) (Q y) := by
      simpa using (hasSum_window hω y).mul_right (Q y)
    constructor
    · refine (q1 hy).1.unique (hasSum_congr' hw fun k => ?_)
      rw [q3 k, hQ]
    · intro i
      have e1 : (A.comp (M₁ i) - (A₁ i).comp M) X = A (M₁ i X) + (-1 : ℝ) • A₁ i (M X) := by
        simp [sub_eq_add_neg]
      rw [e1, q5 i, q6 i]
      have s1 := (q2 i hy).1.add (((q1 hy).2 i).mul_left (-1))
      refine s1.unique (hasSum_congr' (hw.mul_left (y i)) fun k => ?_)
      rw [q4 i k, q3 k, hQ]
      simp only [PiLp.add_apply, latticePoint]
      ring

end PlanarDrift.FreeSum
