module

public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
public import PlanarDrift.Proofs.Flow.Square.Paths
public import PlanarDrift.Proofs.Flow.Square.Percolation
import PlanarDrift.Proofs.Bg.Basic.Square

/-! `Flow.Escape.Stmt` (Lemma 7.3, §7.1) from `Flow.Markov`, `Flow.Percolation` and
`Flow.Paths`. The indices `j` of the paths are relative to the square `V_{j₀}` of the starting
point, so no translation of the law is needed; a unit square with any centre is covered by nine of
the squares `V_j`. -/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace PlanarDrift.FlowSquare

variable {a K : ℝ} {ℓ : ℕ}

/-- The centre `ℓ j`. -/
@[expose] noncomputable def cen (ℓ : ℕ) (j : Fin 2 → ℤ) : Plane := (ℓ : ℝ) • latticePoint j

theorem cen_apply (ℓ : ℕ) (j : Fin 2 → ℤ) (i : Fin 2) : cen ℓ j i = ℓ * j i := by
  simp [cen, latticePoint]

/-- The index of a square `V_j` which contains the point. -/
@[expose] noncomputable def idx (ℓ : ℕ) (x : Plane) : Fin 2 → ℤ := fun i => round (x i / ℓ)

theorem abs_sub_idx (hℓ : 1 ≤ ℓ) (x : Plane) (i : Fin 2) :
    |x i - ℓ * idx ℓ x i| ≤ ℓ / 2 := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h := abs_sub_round (x i / ℓ)
  have e : x i - ℓ * idx ℓ x i = ℓ * (x i / ℓ - round (x i / ℓ)) := by
    rw [idx]; field_simp
  rw [e, abs_mul, abs_of_pos hℓ']
  linarith [mul_le_mul_of_nonneg_left h hℓ'.le]

theorem mem_cell_idx (hℓ : 1 ≤ ℓ) (x : Plane) : x ∈ closure (openSquare (cen ℓ (idx ℓ x)) ℓ) :=
  FracNorms.mem_closure_openSquare (by exact_mod_cast hℓ) fun i => by
    rw [cen_apply]; exact abs_sub_idx hℓ x i

/-- A point on the boundary of `O_j` is in a square `V_{j'}` with `0 < |j' - j| ≤ 2`. -/
theorem idx_frontier (hℓ : 1 ≤ ℓ) (j : Fin 2 → ℤ) {x : Plane}
    (hx : x ∈ frontier (openSquare (cen ℓ j) (3 * ℓ))) :
    0 < ‖idx ℓ x - j‖ ∧ ‖idx ℓ x - j‖ ≤ 2 := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have ho := Norms.isOpen_openSquare (cen ℓ j) (3 * ℓ)
  rw [ho.frontier_eq] at hx
  have h1 := abs_sub_idx hℓ x
  constructor
  · rw [norm_pos_iff]
    intro h0
    refine hx.2 fun i => ?_
    have e : idx ℓ x i = j i := by
      have := congrFun h0 i
      simpa [sub_eq_zero] using this
    rw [cen_apply, ← e]
    linarith [h1 i]
  · refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_
    have h2 := Basic.abs_le_of_mem_closure hx.1 i
    rw [cen_apply] at h2
    have h3 := abs_le.1 h2
    have h4 := abs_le.1 (h1 i)
    have h5 : (ℓ : ℝ) * |((idx ℓ x i - j i : ℤ) : ℝ)| ≤ ℓ * 2 := by
      rw [← abs_of_pos hℓ', ← abs_mul, abs_of_pos hℓ', abs_le]
      push_cast
      constructor <;> linarith
    rw [Pi.sub_apply, Int.norm_eq_abs]
    exact le_of_mul_le_mul_left h5 hℓ'

/-- The squares `O_j`, `j` in one class modulo `4ℤ²`, have distance at least one. -/
theorem one_le_dist (hℓ : 1 ≤ ℓ) (c : Fin 2 → ℤ) {i i' : Fin 2 → ℤ} (hii : i ≠ i') {x y : Plane}
    (hx : x ∈ openSquare (cen ℓ (c + 4 • i)) (3 * ℓ))
    (hy : y ∈ openSquare (cen ℓ (c + 4 • i')) (3 * ℓ)) : 1 ≤ dist x y := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨t, ht⟩ : ∃ t, i t ≠ i' t := by
    by_contra! h
    exact hii (funext h)
  have h1 := abs_lt.1 (hx t)
  have h2 := abs_lt.1 (hy t)
  have e : ∀ i : Fin 2 → ℤ, (c + 4 • i) t = c t + 4 * i t := fun i => by simp
  rw [cen_apply, e] at h1 h2
  have h3 : (1 : ℝ) ≤ |((i t - i' t : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 ht)
  have h4 : |x t - y t| ≤ dist x y := by
    rw [dist_eq_norm]
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (x - y) t)
  refine le_trans ?_ h4
  push_cast at h1 h2 h3
  rcases le_abs.1 h3 with h | h
  · have h5 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ ℓ)
    exact le_abs.2 (.inl (by linarith))
  · have h5 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ ℓ)
    exact le_abs.2 (.inr (by linarith))

/-- The numbers `λ_j` in one class modulo `4ℤ²` are independent, §7.1. -/
theorem iIndepFun_cellExit {μ : Measure Drift} [IsProbabilityMeasure μ] (hμ : FiniteRange μ)
    (hℓ : 1 ≤ ℓ) (hm : ∀ j, Measurable (cellExit a ℓ j))
    (hcut : ∀ j b, cellExit a ℓ j b = cellExit a ℓ j (Drift.cut (openSquare (cen ℓ j) (3 * ℓ)) b))
    (c : Fin 2 → ℤ) : iIndepFun (fun i : Fin 2 → ℤ => cellExit a ℓ (c + 4 • i)) μ := by
  obtain ⟨-, h⟩ := Bg.SeparatedIndep.proof Drift (Fin 2 → ℤ) μ (fun U => Drift.sigma U)
    (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
    (fun U U' hU => hμ U U' U.isOpen U'.isOpen hU)
    (fun i => ⟨openSquare (cen ℓ (c + 4 • i)) (3 * ℓ), Norms.isOpen_openSquare _ _⟩)
    fun i i' hii x hx y hy => one_le_dist hℓ c hii hx hy
  refine h (fun _ => ℝ≥0∞) (fun i => cellExit a ℓ (c + 4 • i)) fun i => ?_
  exact Drift.measurable_sigma (hm (c + 4 • i)) fun b => (hcut (c + 4 • i) b).symm

/-- (7.5), §7.1, for the suprema over the closed squares: `m_j ≤ λ_j^θ m_{j'}` for some
neighbor `j'` of `j`. -/
theorem exists_neighbor (hMk : Flow.Markov.Stmt) (hO : Killed.Order.Stmt) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hℓ : 1 ≤ ℓ) (b : Drift) {O : Set Plane} (hOo : IsOpen O)
    {m : (Fin 2 → ℤ) → ℝ≥0∞} (hm1 : ∀ j, m j ≤ 1)
    (hm : ∀ x, ENNReal.ofReal (exitProb O a b K x) ≤ m (idx ℓ x)) {j : Fin 2 → ℤ}
    (hj : openSquare (cen ℓ j) (3 * ℓ) ⊆ O)
    (hmj : m j = ⨆ y ∈ closure (openSquare (cen ℓ j) ℓ), ENNReal.ofReal (exitProb O a b K y)) :
    ∃ j', 0 < ‖j' - j‖ ∧ ‖j' - j‖ ≤ 2 ∧ m j ≤ cellExit a ℓ j b ^ (K ^ 2)⁻¹ * m j' := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hθ : 0 < (K ^ 2)⁻¹ := by positivity
  set V := openSquare (cen ℓ j) (3 * ℓ) with hV
  have hVo : IsOpen V := Norms.isOpen_openSquare _ _
  -- the neighbor with the largest value
  set N : Set (Fin 2 → ℤ) := {j' | 0 < ‖j' - j‖ ∧ ‖j' - j‖ ≤ 2} with hN
  have hNf : N.Finite := by
    refine (isCompact_closedBall j 2).finite_of_discrete.subset fun j' hj' => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hj'.2
  have hNn : N.Nonempty := by
    refine ⟨j + 1, ?_⟩
    have e : ‖j + 1 - j‖ = 1 := by rw [add_sub_cancel_left]; exact norm_one
    rw [hN, mem_ofPred_eq, e]; norm_num
  obtain ⟨j', hj', hmax⟩ := hNf.exists_maximalFor m N hNn
  have hmax' : ∀ i ∈ N, m i ≤ m j' := fun i hi => (le_total (m i) (m j')).elim id (hmax hi)
  refine ⟨j', hj'.1, hj'.2, ?_⟩
  have htop : m j' ≠ ∞ := ((hm1 j').trans_lt ENNReal.one_lt_top).ne
  have hM : (m j').toReal ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm1 j')⟩
  have key := hMk a K (m j').toReal b O V ha hK b.measurable_coe b.norm_value_le hOo hVo
    (Spaces.isBounded_openSquare _ _) hj hM fun x hx => by
      rw [← ENNReal.ofReal_le_iff_le_toReal htop]
      exact (hm x).trans (hmax' _ (idx_frontier hℓ j hx))
  rw [hmj]
  refine iSup₂_le fun y hy => ?_
  have hyV := Basic.closure_subset_triple (cen ℓ j) hℓ' hy
  have hp0 : 0 ≤ exitProb V a b 1 y :=
    ((hO V V a 1 b hVo hVo le_rfl one_pos b.measurable_coe b.norm_value_le).2.1 y).2.1
  calc _ ≤ ENNReal.ofReal (exitProb V a b 1 y ^ (K ^ 2)⁻¹ * (m j').toReal) :=
        ENNReal.ofReal_le_ofReal (key y hyV)
    _ = ENNReal.ofReal (exitProb V a b 1 y) ^ (K ^ 2)⁻¹ * m j' := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hp0 _), ENNReal.ofReal_toReal htop,
          ENNReal.ofReal_rpow_of_nonneg hp0 hθ.le]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun y _ => ENNReal.ofReal (exitProb V a b 1 y)) y hy

/-- The estimate for the starting points in one square `V_{j₀}`. -/
theorem exists_majorant (hMk : Flow.Markov.Stmt) (hPa : Flow.Paths.Stmt) (hO : Killed.Order.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] (hμ : FiniteRange μ) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hℓ : 1 ≤ ℓ) (hm : ∀ j, Measurable (cellExit a ℓ j)) (hlt : ∀ j b, cellExit a ℓ j b < 1)
    (hcut : ∀ j b, cellExit a ℓ j b = cellExit a ℓ j (Drift.cut (openSquare (cen ℓ j) (3 * ℓ)) b))
    (hE : ∀ j, ∫⁻ b, cellExit a ℓ j b ∂μ ≤ ENNReal.ofReal ((24 * Real.exp 1) ^ (-16 : ℤ)))
    {d : ℝ} (hd : 1 ≤ d) (j₀ : Fin 2 → ℤ) :
    ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
      (∀ b : Drift, ∀ y ∈ closure (openSquare (cen ℓ j₀) ℓ),
        ENNReal.ofReal (exitProb (Metric.ball y d) a b K y) ≤ F b) ∧
      ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(1 / (8 * ℓ) * d / K ^ 2))) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hK0 : 0 < K := by linarith
  have hθ : (K ^ 2)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hK)⟩
  set n := ⌊d / (8 * ℓ)⌋₊ with hn
  have hn1 : (n : ℝ) ≤ d / (8 * ℓ) := Nat.floor_le (by positivity)
  have hn2 : d / (8 * ℓ) < n + 1 := Nat.lt_floor_add_one _
  obtain ⟨F, hFm, hF1, hFE, hF⟩ := hPa Drift μ (fun j => cellExit a ℓ (j₀ + j)) (K ^ 2)⁻¹ n hθ
    (fun j => hm _) (fun j => hlt _) (fun j => hE _) fun c => by
      simpa only [add_assoc] using iIndepFun_cellExit hμ hℓ hm hcut (j₀ + c)
  have hbound : Real.exp (-((K ^ 2)⁻¹ * n)) ≤
      Real.exp 1 * Real.exp (-(1 / (8 * ℓ) * d / K ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hn2.le hθ.1.le
    have h2 : 1 / (8 * ℓ) * d / K ^ 2 = (K ^ 2)⁻¹ * (d / (8 * ℓ)) := by ring
    rw [h2]
    linarith [hθ.2]
  have hp1 : ∀ (U : Set Plane) (b : Drift) (x : Plane), IsOpen U → exitProb U a b K x ≤ 1 :=
    fun U b x hU =>
      ((hO U U a K b hU hU le_rfl hK0 b.measurable_coe b.norm_value_le).2.1 x).2.2.2
  have hof1 : ∀ (U : Set Plane) (b : Drift) (x : Plane), IsOpen U →
      ENNReal.ofReal (exitProb U a b K x) ≤ 1 := fun U b x hU => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hp1 U b x hU)
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl,
      fun b y _ => hof1 _ b y Metric.isOpen_ball, ?_⟩
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hbound)
    rw [h0]; simp
  refine ⟨F, hFm, hF1, fun b y hy => ?_, hFE.trans (ENNReal.ofReal_le_ofReal hbound)⟩
  -- the large square
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have hd8 : 8 * ℓ * n ≤ d := by
    rw [le_div_iff₀ (by positivity)] at hn1; linarith
  set O := openSquare (cen ℓ j₀) (4 * n * ℓ + ℓ) with hOd
  have hOo : IsOpen O := Norms.isOpen_openSquare _ _
  have hOball : O ⊆ Metric.ball y d := by
    intro x hx
    have h2 : ∀ i, |(x - y) i| < 3 * n * ℓ := fun i => by
      have h3 := abs_lt.1 (hx i)
      have h4 := abs_le.1 (Basic.abs_le_of_mem_closure hy i)
      have h5 : (ℓ : ℝ) ≤ n * ℓ := le_mul_of_one_le_left hℓ'.le hn0
      rw [PiLp.sub_apply, abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_lt' (by linarith)]
    have h6 : 0 ≤ 3 * (n : ℝ) * ℓ := by positivity
    have h7 := pow_lt_pow_left₀ (h2 0) (abs_nonneg _) two_ne_zero
    have h8 := pow_lt_pow_left₀ (h2 1) (abs_nonneg _) two_ne_zero
    have h9 : (8 * ℓ * n : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd8 2
    simp only [Real.norm_eq_abs]
    nlinarith
  -- the suprema over the squares
  classical
  set m : (Fin 2 → ℤ) → ℝ≥0∞ := fun j => if ‖j - j₀‖ < 2 * n then
    ⨆ y ∈ closure (openSquare (cen ℓ j) ℓ), ENNReal.ofReal (exitProb O a b K y) else 1 with hmd
  have hm1 : ∀ j, m j ≤ 1 := fun j => by
    simp only [hmd]
    split_ifs
    · exact iSup₂_le fun y _ => hof1 O b y hOo
    · exact le_rfl
  have hmx : ∀ x, ENNReal.ofReal (exitProb O a b K x) ≤ m (idx ℓ x) := fun x => by
    simp only [hmd]
    split_ifs
    · exact le_iSup₂ (f := fun y _ => ENNReal.ofReal (exitProb O a b K y)) x (mem_cell_idx hℓ x)
    · exact hof1 O b x hOo
  have h1 := hF b (fun j => m (j₀ + j)) (fun j => hm1 _) fun j hj => by
    have hj' : ‖j₀ + j - j₀‖ < 2 * n := by rwa [add_sub_cancel_left]
    have hsub : openSquare (cen ℓ (j₀ + j)) (3 * ℓ) ⊆ O := by
      intro x hx i
      have h3 := abs_lt.1 (hx i)
      have h4 : |((j i : ℤ) : ℝ)| ≤ 2 * n - 1 := by
        have h5 := (norm_le_pi_norm j i).trans_lt hj
        rw [Int.norm_eq_abs] at h5
        have h6 : |j i| < 2 * n := by exact_mod_cast h5
        have h7 : |j i| ≤ 2 * n - 1 := by omega
        exact_mod_cast h7
      have h5 : |(ℓ : ℝ) * j i| ≤ ℓ * (2 * n - 1) := by
        rw [abs_mul, abs_of_pos hℓ']; gcongr
      have h6 := abs_le.1 h5
      rw [cen_apply] at h3 ⊢
      rw [Pi.add_apply] at h3
      push_cast at h3
      rw [abs_lt]
      constructor <;> linarith [h3.1, h3.2, h6.1, h6.2]
    obtain ⟨j', k1, k2, k3⟩ := exists_neighbor hMk hO ha hK hℓ b hOo hm1 hmx
      hsub (by simp only [hmd]; rw [ite_eq_left hj'])
    refine ⟨j' - j₀, ?_, ?_, ?_⟩
    · rwa [sub_sub]
    · rwa [sub_sub]
    · simpa using k3
  refine le_trans ?_ h1
  have h00 : ‖j₀ + 0 - j₀‖ < 2 * (n : ℝ) := by simp; linarith
  simp only [hmd]
  rw [ite_eq_left h00, add_zero]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_iSup₂ (f := fun y _ => ENNReal.ofReal (exitProb O a b K y)) y hy)
  exact ((hO O _ a K b hOo Metric.isOpen_ball hOball hK0 b.measurable_coe
    b.norm_value_le).2.1 y).2.2.1

/-- The indices of the points of a unit square. -/
theorem idx_near (hℓ : 1 ≤ ℓ) {x y : Plane} (hy : y ∈ openSquare x 1) :
    idx ℓ y - idx ℓ x ∈ Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-1 : ℤ) 1 := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 := abs_le.1 (abs_sub_idx hℓ x i)
  have h2 := abs_le.1 (abs_sub_idx hℓ y i)
  have h3 := abs_lt.1 (hy i)
  have h4 : (ℓ : ℝ) * ((idx ℓ y i - idx ℓ x i : ℤ) : ℝ) < ℓ * 2 := by
    push_cast; linarith [h1.1, h2.1, h3.2]
  have h5 : (ℓ : ℝ) * (-2) < ℓ * ((idx ℓ y i - idx ℓ x i : ℤ) : ℝ) := by
    push_cast; linarith [h1.2, h2.2, h3.1]
  have h6 : idx ℓ y i - idx ℓ x i < 2 := by
    exact_mod_cast lt_of_mul_lt_mul_left h4 (by linarith)
  have h7 : -2 < idx ℓ y i - idx ℓ x i := by
    exact_mod_cast lt_of_mul_lt_mul_left h5 (by linarith)
  rw [Pi.sub_apply, Finset.mem_Icc]
  omega

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- Lemma 7.3, §7.1. -/
theorem Flow.Escape.proof_of (hMk : Flow.Markov.Stmt) (hPe : Flow.Percolation.Stmt)
    (hO : Killed.Order.Stmt) : Flow.Escape.Stmt := by
  obtain ⟨δ₀, ℓ, hδ₀, _, hℓ3, hPe⟩ := hPe
  have hℓ : 1 ≤ ℓ := by omega
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  refine ⟨δ₀, 9 * Real.exp 1, 1 / (8 * ℓ), hδ₀, by positivity, ?_⟩
  intro μ _ a σ ha hσ hμ hanch K d x hK hd
  have hp := hPe μ a σ ha hσ hanch
  choose F hFm hF1 hF hFE using
    exists_majorant hMk Flow.Paths.proof hO hμ ha hK hℓ (fun j => (hp j).1)
    (fun j => (hp j).2.1) (fun j => (hp j).2.2.1) (fun j => (hp j).2.2.2) hd
  set T := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-1 : ℤ) 1 with hT
  have hTc : T.card = 9 := by rw [hT, Fintype.card_piFinset]; simp
  refine ⟨fun b => min 1 (∑ t ∈ T, F (idx ℓ x + t) b),
    measurable_const.min (Finset.measurable_sum _ fun t _ => hFm _), fun b => min_le_left _ _,
    fun b y hy => ?_, ?_⟩
  · have h1 := hF (idx ℓ y) b y (mem_cell_idx hℓ y)
    refine le_min (h1.trans (hF1 _ b)) (h1.trans ?_)
    have h2 := Finset.single_le_sum (f := fun t => F (idx ℓ x + t) b) (fun _ _ => bot_le)
      (idx_near hℓ hy)
    simpa using h2
  · calc _ ≤ ∫⁻ b, ∑ t ∈ T, F (idx ℓ x + t) b ∂μ := lintegral_mono fun b => min_le_right _ _
      _ = ∑ t ∈ T, ∫⁻ b, F (idx ℓ x + t) b ∂μ := lintegral_finsetSum _ fun t _ => hFm _
      _ ≤ ∑ _t ∈ T, _ := Finset.sum_le_sum fun t _ => hFE _
      _ = _ := by
        rw [Finset.sum_const, hTc, nsmul_eq_mul, mul_assoc (9 : ℝ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        norm_num

end PlanarDrift

end
