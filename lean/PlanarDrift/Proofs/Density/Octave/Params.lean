module

public import PlanarDrift.Proofs.Density.AssemblyBasic
public import PlanarDrift.Defs.Shell
public import PlanarDrift.Statements.Flow.Main

/-! The parameters of one octave, (9.3), §9.1: what the proofs of Subsection 9.1 use
about `g_ℓ`, `ā_ℓ` and `η² Q_ℓ` under the induction statement. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.DensOctave

variable {μ : Measure Drift} {Q P₀ : ℝ}

/-- "`η` is small depending on `C_*` and `P`": a property of small `g > 0` holds for the coupling at
every length. -/
lemma underInduction_eventually {p : ℝ → ℝ → ℝ → Prop} (hQ : 0 < Q)
    (h : ∀ Cst P : ℝ, 1 ≤ Cst → ∀ᶠ g in 𝓝[>] (0 : ℝ), p Cst P g) :
    UnderInduction μ Q P₀ fun Cst P η _ => ∀ r, p Cst P (coupling η Q r) := by
  intro Cst P hCst _
  obtain ⟨e, he, h'⟩ := exists_eta_of_eventually (h Cst P hCst) hQ
  exact ⟨e, he, fun η hη R _ _ r => h' η hη r⟩

/-- The induction statement itself. -/
lemma underInduction_self : UnderInduction μ Q P₀ fun Cst P η R =>
    1 ≤ Cst ∧ 0 < η ∧ ∀ r ∈ Icc 1 R, InductionAt μ Q η Cst P r :=
  fun _ _ hCst _ => ⟨1, one_pos, fun _ hη _ _ hI => ⟨hCst, hη.1, hI⟩⟩

/-- `ā_ℓ ∈ [1/2, 2]` and `η² Q_ℓ = 4π ā_ℓ² ĝ_ℓ ≤ C g_ℓ`, §9.1, by Proposition p.flow. -/
lemma exists_flow (hF : Flow.Running.Stmt) [IsProbabilityMeasure μ] (hμ : IsDriftLaw μ Q) :
    ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ ℓ ∈ Icc 1 R,
      runningDiffusivity μ η ℓ ∈ Icc (1 / 2 : ℝ) 2 ∧
      η ^ 2 * runningStrength μ η ℓ ≤ 32 * Real.pi * coupling η Q ℓ := by
  obtain ⟨C, P₀, h⟩ := hF μ Q hμ
  have hQ := hμ.nondegenerate
  have h1 : UnderInduction μ Q P₀ fun _ _ η R => ∀ ℓ ∈ Icc 1 R,
      |(runningCoupling μ η ℓ)⁻¹ - (coupling η Q ℓ)⁻¹| ≤ C * coupling η Q ℓ ^ (-(9 / 10) : ℝ) ∧
      |runningDiffusivity μ η ℓ - 1| ≤ C * coupling η Q 1 ^ (3 / 5 : ℝ) := by
    intro Cst P hCst hP
    obtain ⟨e₁, he₁, h₁⟩ := h Cst P hCst hP
    obtain ⟨e₂, he₂, h₂⟩ := exists_eta_of_eventually (eventually_le one_pos) hQ
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun η hη R hR hI ℓ hℓ => ?_⟩
    have hg := h₂ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ R
    have hle : ℓ ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R := by
      have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (coupling_pos hη.1 hQ R) hg
        (by norm_num : (-(1 / 4) : ℝ) ≤ 0)
      have h0 : 0 ≤ R := zero_le_one.trans hR
      exact hℓ.2.trans (le_mul_of_one_le_left h0 this)
    obtain ⟨-, a, -, c⟩ := h₁ η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hI ℓ ℓ hℓ.1 le_rfl hle
    exact ⟨a, c⟩
  have h2 : UnderInduction μ Q P₀ fun _ _ η _ => ∀ r, C * coupling η Q r ^ (1 / 10 : ℝ) ≤ 1 / 2 ∧
      C * coupling η Q r ^ (3 / 5 : ℝ) ≤ 1 / 2 :=
    underInduction_eventually hQ fun _ _ _ =>
      (eventually_const_mul_rpow_le C (by norm_num) (by norm_num)).and
        (eventually_const_mul_rpow_le C (by norm_num) (by norm_num))
  refine ⟨max P₀ P₀, (h1.and h2).mono le_rfl fun Cst P η R _ hη _ hX ℓ hℓ => ?_⟩
  obtain ⟨⟨a, b⟩, d⟩ := hX.imp (fun h => h ℓ hℓ) id
  have hg := coupling_pos hη hQ ℓ
  set g := coupling η Q ℓ
  have hā : runningDiffusivity μ η ℓ ∈ Icc (1 / 2 : ℝ) 2 := by
    have := abs_le.1 (b.trans (d 1).2)
    constructor <;> linarith [this.1, this.2]
  refine ⟨hā, ?_⟩
  have e1 : C * g ^ (-(9 / 10) : ℝ) ≤ (2 * g)⁻¹ := by
    calc C * g ^ (-(9 / 10) : ℝ) = C * g ^ (1 / 10 : ℝ) * g⁻¹ := by
          rw [mul_assoc, ← Real.rpow_neg_one g, ← Real.rpow_add hg]; norm_num
      _ ≤ 1 / 2 * g⁻¹ := by gcongr; exact (d ℓ).1
      _ = _ := by rw [mul_inv]; norm_num
  have e2 : (2 * g)⁻¹ ≤ (runningCoupling μ η ℓ)⁻¹ := by
    have h3 := (abs_le.1 (a.trans e1)).1
    have : g⁻¹ = 2 * (2 * g)⁻¹ := by rw [mul_inv]; ring
    linarith
  have e3 : 0 < runningCoupling μ η ℓ := inv_pos.1 ((by positivity : 0 < (2 * g)⁻¹).trans_le e2)
  have e4 : runningCoupling μ η ℓ ≤ 2 * g := (inv_le_inv₀ (by positivity) e3).1 e2
  have hp := Real.pi_pos
  have h0 : 0 < runningDiffusivity μ η ℓ := by linarith [hā.1]
  have e5 : η ^ 2 * runningStrength μ η ℓ =
      runningCoupling μ η ℓ * (4 * Real.pi * runningDiffusivity μ η ℓ ^ 2) := by
    rw [runningCoupling, div_mul_cancel₀ _ (by positivity)]
  rw [e5]
  calc _ ≤ 2 * g * (4 * Real.pi * 2 ^ 2) := by gcongr; exact hā.2
    _ = _ := by ring

/-- The lengths of an octave. -/
lemma octave_bounds {η R ℓ K s : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hg1 : coupling η Q ℓ ≤ 1)
    (h : IsOctave η Q R ℓ K s) : ℓ ∈ Icc 1 R ∧ 1 / 2 ≤ K ∧ 0 < s := by
  have hg := coupling_pos hη hQ ℓ
  have h1 : 1 ≤ ℓ := ((one_le_inv₀ hg).2 hg1).trans h.coupling_inv_le
  have h2 : 1 / 2 ≤ K := by
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1
      (by norm_num : (-(1 / 20) : ℝ) ≤ 0)
    linarith [h.factor.1]
  exact ⟨⟨h1, h.le⟩, h2, by rw [h.eq]; nlinarith⟩

end PlanarDrift.DensOctave
