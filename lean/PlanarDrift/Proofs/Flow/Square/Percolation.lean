module

public import PlanarDrift.Statements.Flow.Escape
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Flow.Square.Exit
import PlanarDrift.Proofs.Bg.Basic.Square

/-! `Flow.Percolation.Stmt` (`u.s7.exit`, second part, (7.4), §7.1): the numbers
`λ_j` are measurable, less than one and local, and small in the mean, since a point of `V_j` is in
the middle of a square of side `ℓ` with integer centre inside `O_j`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSquare

variable {a σ δ : ℝ} {ℓ : ℕ}

/-- The exit probability is continuous in the drift and in the point. -/
theorem continuousOn_exitProb (hC : Killed.Continuous.Stmt) (a : ℝ) {U : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun q : Drift × Plane => exitProb U a q.1 r q.2) (univ ×ˢ U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  have h := (hC U a (r ^ 2)⁻¹ hU (.inl (by positivity)) (fun _ => 1) (memLp_const 1) _
    (.inl rfl)).1
  simp only [exitProb_eq]
  exact continuousOn_const.sub (continuousOn_const.mul h)

/-- The supremum of the exit probability over a compact set is measurable in the drift. -/
theorem measurable_iSup_exitProb (hC : Killed.Continuous.Stmt) (a : ℝ) {U : Set Plane}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) {S : Set Plane}
    (hS : S ⊆ U) :
    Measurable fun b : Drift => ⨆ y ∈ S, ENNReal.ofReal (exitProb U a b r y) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun y hy => ?_)
  have h : Continuous fun b : Drift => exitProb U a b r y := by
    have h1 := continuousOn_exitProb hC a hU hUb hr
    rw [← continuousOn_univ]
    exact h1.comp (f := fun b : Drift => (b, y)) (by fun_prop) fun b _ => ⟨mem_univ _, hS hy⟩
  exact (ENNReal.continuous_ofReal.comp h).lowerSemicontinuous

/-- Goodness is monotone in the parameter. -/
theorem isGoodCells_mono {b : Plane → Plane} {δ' : ℝ} (h : δ ≤ δ') {z : Plane}
    (hg : IsGoodCells a b σ δ z ℓ) : IsGoodCells a b σ δ' z ℓ := fun k =>
  ⟨(hg k).residual.trans (ENNReal.ofReal_le_ofReal h), fun z' hz =>
    ((hg k).excess z' hz).trans (ENNReal.ofReal_le_ofReal h)⟩

/-- The integer points at distance at most `ℓ` of `ℓ j`. -/
@[expose] def near (ℓ : ℕ) (j : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (ℓ * j i - ℓ) (ℓ * j i + ℓ)

theorem card_near (hℓ : 1 ≤ ℓ) (j : Fin 2 → ℤ) : ((near ℓ j).card : ℝ) ≤ 9 * (ℓ : ℝ) ^ 2 := by
  have h : (near ℓ j).card = (2 * ℓ + 1) ^ 2 := by
    rw [near, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [h]
  have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  push_cast
  nlinarith

/-- A point of `V_j` is in the middle of a square of side `ℓ` with centre in `ℤ²` which is in `O_j`,
and its cells are unit squares with centres in `near ℓ j`. -/
theorem exists_centre (hodd : Odd ℓ) (j : Fin 2 → ℤ) {y : Plane}
    (hy : y ∈ closure (openSquare ((ℓ : ℝ) • latticePoint j) ℓ)) :
    ∃ n : Fin 2 → ℤ, y ∈ openSquare (latticePoint n) 2 ∧
      openSquare (latticePoint n) ℓ ⊆ openSquare ((ℓ : ℝ) • latticePoint j) (3 * ℓ) ∧
      ∀ k : Fin 2 → Fin ℓ, ∃ n' ∈ near ℓ j, subCentre (latticePoint n) ℓ ℓ k = latticePoint n' := by
  obtain ⟨m, hm⟩ := hodd
  have hmR : (ℓ : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hℓ : (ℓ : ℝ) ≠ 0 := by rw [hmR]; positivity
  have hyi : ∀ i, |y i - ℓ * j i| ≤ ℓ / 2 := fun i => by
    simpa [latticePoint] using Basic.abs_le_of_mem_closure hy i
  have hr : ∀ i, |y i - round (y i)| ≤ 1 / 2 := fun i => abs_sub_round _
  have hn : ∀ i, |(round (y i) - ℓ * j i : ℤ)| ≤ m + 1 := fun i => by
    have h1 : |((round (y i) - ℓ * j i : ℤ) : ℝ)| < m + 2 := by
      have := abs_le.1 (hyi i)
      have := abs_le.1 (hr i)
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |(round (y i) - ℓ * j i : ℤ)| < m + 2 := by exact_mod_cast h1
    omega
  refine ⟨fun i => round (y i), fun i => ?_, fun x hx i => ?_, fun k => ?_⟩
  · have := hr i
    simp only [latticePoint]
    linarith
  · have h1 := abs_lt.1 (hx i)
    have h2 : |((round (y i) - ℓ * j i : ℤ) : ℝ)| ≤ m + 1 := by exact_mod_cast hn i
    have h3 := abs_le.1 h2
    push_cast at h3
    have hm0 : (0 : ℝ) ≤ m := by positivity
    simp only [latticePoint] at h1
    simp only [latticePoint, PiLp.smul_apply, smul_eq_mul]
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · refine ⟨fun i => round (y i) + (k i : ℤ) - m, ?_, ?_⟩
    · rw [near, Fintype.mem_piFinset]
      intro i
      have h1 := abs_le.1 (hn i)
      have h2 := (k i).2
      rw [Finset.mem_Icc]
      constructor <;> omega
    · ext i
      simp only [subCentre, latticePoint, div_self hℓ]
      push_cast
      rw [hmR]
      ring

/-- The number `λ_j` if the cells around `V_j` are good. -/
theorem cellExit_le (hO : Killed.Order.Stmt) {ε : ℝ} (hodd : Odd ℓ) (b : Drift)
    (hE : ∀ z : Plane, IsGoodCells a b σ δ z ℓ → ∀ y ∈ openSquare z 2,
      exitProb (openSquare z ℓ) a b 1 y ≤ ε) (j : Fin 2 → ℤ)
    (hg : ∀ n ∈ near ℓ j, IsGoodCell a b σ δ (latticePoint n)) :
    cellExit a ℓ j b ≤ ENNReal.ofReal ε := by
  refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨n, hy2, hsub, hcells⟩ := exists_centre hodd j hy
  refine (((hO _ _ a 1 b (Norms.isOpen_openSquare _ _) (Norms.isOpen_openSquare _ _) hsub one_pos
    b.measurable_coe b.norm_value_le).2.1 y).2.2.1).trans (hE _ (fun k => ?_) y hy2)
  obtain ⟨n', hn', he⟩ := hcells k
  rw [he]
  exact hg n' hn'

theorem cellExit_lt_one (hC : Killed.Continuous.Stmt) (hO : Killed.Order.Stmt) (hℓ : 1 ≤ ℓ)
    (j : Fin 2 → ℤ) (b : Drift) : cellExit a ℓ j b < 1 := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set c := (ℓ : ℝ) • latticePoint j
  have ho := Norms.isOpen_openSquare c (3 * ℓ)
  have hsub := Basic.closure_subset_triple c hℓ'
  have hc : ContinuousOn (fun y => exitProb (openSquare c (3 * ℓ)) a b 1 y)
      (closure (openSquare c ℓ)) :=
    (continuousOn_exitProb hC a ho (Spaces.isBounded_openSquare _ _) one_pos).comp
      (f := fun y => (b, y)) (by fun_prop) fun y hy => ⟨mem_univ _, hsub hy⟩
  obtain ⟨y₀, hy₀, hmax⟩ := (Lines.isCompact_closure_square c ℓ).exists_isMaxOn
    ⟨c, subset_closure fun i => by simpa using hℓ'⟩ hc
  have h1 := (hO _ _ a 1 b ho ho le_rfl one_pos b.measurable_coe b.norm_value_le).2.2.2.1 y₀
    (hsub hy₀)
  refine lt_of_le_of_lt (iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal (hmax hy)) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1

theorem cellExit_cut (hLoc : Killed.Local.Stmt) (j : Fin 2 → ℤ) (b : Drift) :
    cellExit a ℓ j b =
      cellExit a ℓ j (Drift.cut (openSquare ((ℓ : ℝ) • latticePoint j) (3 * ℓ)) b) := by
  set U := openSquare ((ℓ : ℝ) • latticePoint j) (3 * ℓ) with hU
  have ho : IsOpen U := Norms.isOpen_openSquare _ _
  have h := (hLoc U a 1 b (Drift.cut U b) ho (.inl one_pos) b.measurable_coe b.norm_value_le
    (Drift.cut U b).measurable_coe (Drift.cut U b).norm_value_le ?_).1
  · simp only [cellExit, ← hU, exitProb, killedLaw, one_pow, inv_one, h]
  · filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b ho.measurableSet),
      ae_restrict_mem ho.measurableSet] with x hx hxU
    rw [hx, indicator_of_mem hxU]

/-- The mean of a function which is at most one, and at most `ε` outside a set of small measure. -/
theorem lintegral_le_of_bad {μ : Measure Drift} [IsProbabilityMeasure μ] {F : Drift → ℝ≥0∞}
    (h1 : ∀ b, F b ≤ 1) {ε κ : ℝ≥0∞} {B : Set Drift} (hB : μ B ≤ κ) (h2 : ∀ b ∉ B, F b ≤ ε) :
    ∫⁻ b, F b ∂μ ≤ ε + κ := by
  calc _ ≤ ∫⁻ b, (ε + (toMeasurable μ B).indicator 1 b) ∂μ := by
        refine lintegral_mono fun b => ?_
        by_cases hb : b ∈ toMeasurable μ B
        · simpa [hb] using (h1 b).trans le_add_self
        · simpa [hb] using h2 b fun h => hb (subset_toMeasurable μ B h)
    _ = ε + μ B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable μ B), measure_toMeasurable]
    _ ≤ _ := by gcongr

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- `u.s7.exit`, second part, (7.4), §7.1. -/
theorem Flow.Percolation.proof_of (hE : Flow.Exit.Stmt) (hC : Killed.Continuous.Stmt)
    (hO : Killed.Order.Stmt) (hLoc : Killed.Local.Stmt) : Flow.Percolation.Stmt := by
  obtain ⟨δ₁, C, c, hδ₁, hc, hE⟩ := hE
  set ε : ℝ := (24 * Real.exp 1) ^ (-16 : ℤ) with hε
  have hε0 : 0 < ε := by positivity
  -- the choice of the side
  obtain ⟨ℓ, hodd, hℓ, hℓε⟩ : ∃ ℓ : ℕ, Odd ℓ ∧ 3 ≤ ℓ ∧ C * Real.exp (-(c * ℓ)) ≤ ε / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * |C| / ε / c)
    refine ⟨2 * n + 3, ⟨n + 1, by ring⟩, by omega, ?_⟩
    have h1 : 2 * |C| / ε ≤ c * (2 * n + 3 : ℕ) := by
      rw [div_le_iff₀ hc] at hn
      push_cast
      nlinarith [mul_nonneg hc.le (by positivity : (0 : ℝ) ≤ n)]
    have h2 := Real.add_one_le_exp (c * (2 * n + 3 : ℕ))
    rw [div_le_iff₀ hε0] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h3 := mul_le_mul_of_nonneg_right h2 hε0.le
    linarith [le_abs_self C]
  have hℓ0 : (0 : ℝ) < ℓ := by positivity
  refine ⟨min δ₁ (ε / (18 * ℓ ^ 2)), ℓ, by positivity, hodd, hℓ, ?_⟩
  intro μ _ a σ ha hσ hanch j
  have hsub := Basic.closure_subset_triple ((ℓ : ℝ) • latticePoint j) hℓ0
  refine ⟨measurable_iSup_exitProb hC a (Norms.isOpen_openSquare _ _)
    (Spaces.isBounded_openSquare _ _) one_pos hsub, cellExit_lt_one hC hO (by omega) j,
    cellExit_cut hLoc j, ?_⟩
  set δ₀ := min δ₁ (ε / (18 * ℓ ^ 2))
  have hδ₀ : 0 ≤ δ₀ := by positivity
  have hB : μ (⋃ n ∈ near ℓ j, {b : Drift | ¬IsGoodCell a b σ δ₀ (latticePoint n)}) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => hanch n).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ 9 * (ℓ : ℝ) ^ 2 * (ε / (18 * ℓ ^ 2)) :=
          mul_le_mul (card_near (by omega) j) (min_le_right _ _) hδ₀ (by positivity)
      _ = _ := by field_simp; ring
  refine (lintegral_le_of_bad (ε := ENNReal.ofReal (ε / 2))
    (fun b => (cellExit_lt_one hC hO (by omega) j b).le) hB
    fun b hb => ?_).trans ?_
  · simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hb
    refine cellExit_le (σ := σ) (δ := δ₀) hO hodd b (fun z hz y hy => ?_) j hb
    exact (hE a σ b z ℓ ha b.measurable_coe b.norm_value_le hσ hodd hℓ
      (isGoodCells_mono (min_le_left _ _) hz) y hy).trans hℓε
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end PlanarDrift

end
