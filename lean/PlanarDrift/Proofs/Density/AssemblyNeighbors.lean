module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Neighbors
public import PlanarDrift.Statements.Density.Suprema

/-! Assembly of Proposition 9.3 (§9.2): induction over the length by factors of 300, from
(9.13), the two parts of (9.14), and the bound of `D_r` at lengths up to `300/η`.
The constant `C₀` is fixed before `α`, and `α` is raised to `α₀(C₀)`. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace PlanarDrift

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {D : Drift → ℝ}

/-- Exponential moments of smaller order, by Jensen's inequality. -/
lemma lintegral_exp_mono (hD : Measurable D) {α α' C : ℝ} (hα : 0 < α) (h : α ≤ α')
    (hb : ∫⁻ b, ENNReal.ofReal (Real.exp (α' * D b)) ∂μ ≤ ENNReal.ofReal (Real.exp (C * α'))) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (α * D b)) ∂μ ≤ ENNReal.ofReal (Real.exp (C * α)) := by
  have hα' : 0 < α' := hα.trans_le h
  have ht : 0 ≤ α / α' := by positivity
  have ht' : 0 ≤ 1 - α / α' := sub_nonneg.2 ((div_le_one hα').2 h)
  have e : ∀ x : ℝ, ENNReal.ofReal (Real.exp (α' * x)) ^ (α / α') =
      ENNReal.ofReal (Real.exp (α * x)) := fun x => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun b => ENNReal.ofReal (Real.exp (α' * D b))) (g := fun _ => 1)
    (hD.const_mul α').exp.ennreal_ofReal.aemeasurable aemeasurable_const ht ht' (by ring)
  simp only [e, ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h1
  refine h1.trans ((ENNReal.rpow_le_rpow hb ht).trans (le_of_eq ?_))
  rw [mul_comm C, e, mul_comm]

/-- An exponential moment, from a bound outside an event and the moment of twice the order. -/
lemma lintegral_exp_split (hD : Measurable D) {α C : ℝ} (hα : 0 ≤ α) :
    ∫⁻ b, ENNReal.ofReal (Real.exp (α * D b)) ∂μ ≤ ENNReal.ofReal (Real.exp (α * C)) +
      (∫⁻ b, ENNReal.ofReal (Real.exp (2 * α * D b)) ∂μ) ^ (1 / 2 : ℝ) *
        μ {b | C < D b} ^ (1 / 2 : ℝ) := by
  have hE : MeasurableSet {b | C < D b} := measurableSet_lt measurable_const hD
  have e : ∀ x : ℝ, ENNReal.ofReal (Real.exp (2 * α * x)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.exp (α * x)) := fun x => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (p := 1 / 2) (q := 1 / 2)
    (f := fun b => ENNReal.ofReal (Real.exp (2 * α * D b)))
    (g := {b | C < D b}.indicator fun _ => 1)
    (hD.const_mul (2 * α)).exp.ennreal_ofReal.aemeasurable
    (measurable_const.indicator hE).aemeasurable (by norm_num) (by norm_num) (by norm_num)
  rw [show ∫⁻ b, {b | C < D b}.indicator (fun _ => (1 : ℝ≥0∞)) b ∂μ = μ {b | C < D b} from
    lintegral_indicator_one hE] at h1
  refine le_trans ?_ (add_le_add le_rfl h1)
  calc _ ≤ ∫⁻ b, (ENNReal.ofReal (Real.exp (α * C)) +
        ENNReal.ofReal (Real.exp (2 * α * D b)) ^ (1 / 2 : ℝ) *
          {b | C < D b}.indicator (fun _ => (1 : ℝ≥0∞)) b ^ (1 / 2 : ℝ)) ∂μ := by
        refine lintegral_mono fun b => ?_
        by_cases hb : C < D b
        · simp only [e, indicator_of_mem (show b ∈ {b | C < D b} from hb), ENNReal.one_rpow,
            mul_one]
          exact le_add_self
        · refine le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          exact mul_le_mul_of_nonneg_left (not_lt.1 hb) hα
    _ = _ := by rw [lintegral_add_left measurable_const]; simp

end

/-- (9.10) for a larger order implies it for the smaller orders. -/
lemma NeighborBound.mono (hS : Density.NeighborSup.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {η C₀ α α' t t' : ℝ} (hη : 0 ≤ η) (hα : 0 < α) (h : α ≤ α')
    (ht : t ≤ t') (hN : NeighborBound μ η C₀ α' t') : NeighborBound μ η C₀ α t :=
  fun r hr hrt y v hv => lintegral_exp_mono
    (((hS.2.2.2 η r hη hr).1 y v hv).mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl) hα h
    (hN r hr (hrt.trans ht) y v hv)

/-- The step from `r/300` to `r`, §9.2, with numbers. -/
lemma neighbors_number_le {α C₁ C₀ g : ℝ} (hα : 1 ≤ α) (hC₁ : 0 ≤ C₁) (hC₀ : C₁ + 1 ≤ C₀)
    (hg1 : Real.exp (C₀ * α) ^ 600 * g ≤ 1) :
    ENNReal.ofReal (Real.exp (α * C₁)) + ENNReal.ofReal (Real.exp (C₀ * α) ^ 600) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal g ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp (C₀ * α)) := by
  have h1 : ENNReal.ofReal (Real.exp (C₀ * α) ^ 600) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal g ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_one]
    exact ENNReal.rpow_le_one (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hg1)
      (by norm_num)
  refine (add_le_add le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 1 ≤ Real.exp (α * C₁) := Real.one_le_exp (by positivity)
  have h3 : 2 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  calc Real.exp (α * C₁) + 1 ≤ Real.exp (α * C₁) * Real.exp α := by nlinarith
    _ = Real.exp ((C₁ + 1) * α) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

/-- Proposition 9.3, §9.2. -/
theorem Density.Neighbors.proof_of (hR : Density.Recursion.Stmt) (hB : Density.TypicalBound.Stmt)
    (hP : Density.TypicalProb.Stmt) (hS : Density.NeighborSup.Stmt) : Density.Neighbors.Stmt := by
  intro μ _ Q hQ
  obtain ⟨δ₀, C₁', hδ₀, hB⟩ := hB
  obtain ⟨P₀, hP⟩ := hP μ Q hQ
  obtain ⟨C₂, hC₂⟩ := hS.2.1 300
  obtain ⟨C₁, hC₁, hCC⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ C₁' ≤ C₁ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₀, h1C, h2C⟩ : ∃ C₀ : ℝ, C₁ + 1 ≤ C₀ ∧ C₂ ≤ C₀ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C₀, P₀, by linarith, fun α hα => ?_⟩
  obtain ⟨α₀, hα₀, hP⟩ := hP C₀
  obtain ⟨α', hα', hαα, hαα₀⟩ : ∃ α' : ℝ, 1 ≤ α' ∧ α ≤ α' ∧ α₀ ≤ α' :=
    ⟨max α α₀, hα.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  have hs := (UnderInduction.of_eventually (μ := μ) (P₀ := P₀) hQ.nondegenerate
    (eventually_le (inv_pos.2 (pow_pos (Real.exp_pos (C₀ * α')) 600)))).and
    (UnderInduction.of_small (μ := μ) (Q := Q) (P₀ := P₀) (e := 1) one_pos)
  refine ((hP δ₀ hδ₀).and hs).mono (by simp) ?_
  rintro Cst P η R - hη - ⟨k₁, k₂, hη1⟩
  refine NeighborBound.mono hS hη.le (by linarith) hαα le_rfl (α' := α') (t' := R) ?_
  -- the induction over the length
  have key : ∀ n : ℕ, ∀ t ≤ R, t ≤ 300 ^ n * (300 / η) → NeighborBound μ η C₀ α' t := by
    intro n
    induction n with
    | zero =>
      intro t _ ht r hr hrt y v hv
      have hηr : η * r ≤ 300 := by
        calc η * r ≤ η * (300 / η) := by gcongr; linarith
          _ = 300 := by field_simp
      calc _ ≤ ∫⁻ _ : Drift, ENNReal.ofReal (Real.exp (C₀ * α')) ∂μ := by
            refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            rw [mul_comm C₀]
            gcongr
            exact (hC₂ η r b y v hη.le hr hηr b.measurable_coe b.norm_value_le hv).trans h2C
        _ = _ := by simp
    | succ n ih =>
      intro t htR ht r hr hrt y v hv
      rcases le_or_gt r (300 / η) with hrη | hrη
      · exact ih r (hrt.trans htR) (hrη.trans (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by norm_num)))) r hr le_rfl y v hv
      have hr300 : 300 ≤ r := by
        have : (300 : ℝ) ≤ 300 / η := by rw [le_div_iff₀ hη]; linarith
        linarith
      have hN : NeighborBound μ η C₀ α' (r / 300) := ih (r / 300) (by linarith) (by
        rw [pow_succ] at ht; linarith)
      obtain ⟨-, hg1⟩ := k₂ r
      obtain ⟨h300, hNr, δ, hδ, hδ', hprob⟩ := k₁ r _ hrη (hrt.trans htR) rfl
        (NeighborBound.mono hS hη.le (by linarith) hαα₀ le_rfl hN)
      have hD : Measurable fun b : Drift => neighborSup η b r y v :=
        ((hS.2.2.2 η r hη.le hr).1 y v hv).mono (Drift.sigma_le isOpen_ball.measurableSet) le_rfl
      -- a lattice vector near `r v`
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ range latticePoint, ∀ i, |u i - r * v i| ≤ 1 / 2 :=
        ⟨_, ⟨fun i => round (r * v i), rfl⟩, fun i => by
          rw [abs_sub_comm]; exact abs_sub_round (r * v i)⟩
      have hE : μ {b : Drift | C₁ < neighborSup η b r y v} ≤ ENNReal.ofReal (coupling η Q r) := by
        refine (measure_mono ?_).trans (hprob y u)
        intro b hb hT
        have hT' := hB μ Q hQ η r δ y v u _ b hη hη1 h300 hNr hv hu huv hδ hδ' hT
        exact (lt_of_lt_of_le hb (hT'.trans hCC)).false
      have h2 := hR μ Q η α' (r / 1) (Real.exp (C₀ * α')) hQ hη.le hα' (by linarith)
        (fun y v hv => by rw [div_one]; exact hN (r / 300) (by linarith) le_rfl y v hv) y v hv
      rw [div_one] at h2
      refine (lintegral_exp_split hD (C := C₁) (by linarith)).trans (le_trans ?_
        (neighbors_number_le (g := coupling η Q r) hα' hC₁ h1C ?_))
      · gcongr
      · rw [← le_div_iff₀' (by positivity), one_div]; exact hg1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 300)
  refine key n R le_rfl (hn.le.trans (le_mul_of_one_le_right (by positivity) ?_))
  rw [le_div_iff₀ hη]; linarith

end PlanarDrift
