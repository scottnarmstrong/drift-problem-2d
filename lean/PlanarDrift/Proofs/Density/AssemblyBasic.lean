module

public import PlanarDrift.Defs.Density
public import PlanarDrift.Proofs.Excess.Coupling

/-! Rules for `UnderInduction`, the order of the constants in Sections 9 and 10: conjunction,
consequence, and "`η` is small" in the form that a property which holds for small `g > 0` holds for
the coupling at every length. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PlanarDrift

variable {μ : Measure Drift} {Q P₀ P₁ : ℝ} {X Y : ℝ → ℝ → ℝ → ℝ → Prop}

/-- Two statements which hold under the induction statement hold together. -/
lemma UnderInduction.and (hX : UnderInduction μ Q P₀ X) (hY : UnderInduction μ Q P₁ Y) :
    UnderInduction μ Q (max P₀ P₁) fun Cst P η R => X Cst P η R ∧ Y Cst P η R := by
  intro Cst P hCst hP
  obtain ⟨e₁, he₁, h₁⟩ := hX Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨e₂, he₂, h₂⟩ := hY Cst P hCst ((le_max_right _ _).trans hP)
  exact ⟨min e₁ e₂, lt_min he₁ he₂, fun η hη R hR hI =>
    ⟨h₁ η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hI,
      h₂ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ R hR hI⟩⟩

/-- Consequences; the coupling is positive and `P` is at least `P₁`. -/
lemma UnderInduction.mono (hX : UnderInduction μ Q P₀ X) (h : P₀ ≤ P₁)
    (hXY : ∀ Cst P η R : ℝ, P₁ ≤ P → 0 < η → 1 ≤ R → X Cst P η R → Y Cst P η R) :
    UnderInduction μ Q P₁ Y := by
  intro Cst P hCst hP
  obtain ⟨e₁, he₁, h₁⟩ := hX Cst P hCst (h.trans hP)
  exact ⟨e₁, he₁, fun η hη R hR hI => hXY Cst P η R hP hη.1 hR (h₁ η hη R hR hI)⟩

/-- A property of small positive numbers holds for the coupling at every length. -/
lemma UnderInduction.of_eventually {p : ℝ → Prop} (hQ : 0 < Q)
    (h : ∀ᶠ g in 𝓝[>] (0 : ℝ), p g) :
    UnderInduction μ Q P₀ fun _ _ η _ => ∀ r, 0 < coupling η Q r ∧ p (coupling η Q r) := by
  intro Cst P _ _
  obtain ⟨e, he, h'⟩ := exists_eta_of_eventually h hQ
  exact ⟨e, he, fun η hη R _ _ r => ⟨coupling_pos hη.1 hQ r, h' η hη r⟩⟩

/-- "`η` is small." -/
lemma UnderInduction.of_small {e : ℝ} (he : 0 < e) :
    UnderInduction μ Q P₀ fun _ _ η _ => η ≤ e :=
  fun _ _ _ _ => ⟨e, he, fun _ hη _ _ _ => hη.2⟩

/-- `𝒮(R)` contains `𝒮(R')` for `1 ≤ R' ≤ R`. -/
lemma UnderInduction.of_le (hX : UnderInduction μ Q P₀ X) :
    UnderInduction μ Q P₀ fun Cst P η R => ∀ R' ∈ Icc 1 R, X Cst P η R' := by
  intro Cst P hCst hP
  obtain ⟨e₁, he₁, h₁⟩ := hX Cst P hCst hP
  exact ⟨e₁, he₁, fun η hη R _ hI R' hR' =>
    h₁ η hη R' hR'.1 fun r hr => hI r ⟨hr.1, hr.2.trans hR'.2⟩⟩

/-- `C g^{-B} ≤ g^{-B'}` for small `g`, if `B < B'`. -/
lemma eventually_absorb (C : ℝ) {B B' : ℝ} (h : B < B') :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), C * g ^ (-B) ≤ g ^ (-B') :=
  eventually_const_mul_rpow_le_rpow C (by linarith)

/-- A larger exponent gives a larger power of `g⁻¹`, for `0 < g ≤ 1`. -/
lemma ofReal_rpow_neg_mono {g B B' : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (h : B ≤ B') :
    ENNReal.ofReal (g ^ (-B)) ≤ ENNReal.ofReal (g ^ (-B')) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith))

end PlanarDrift
