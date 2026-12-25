module

public import PlanarDrift.Statements.Model.Killed
public import PlanarDrift.Proofs.Bg.Hoelder.DriftHolder
public import PlanarDrift.Proofs.Model.KilledA.Born
public import PlanarDrift.Proofs.Model.KilledA.Major

/-! The double limit applied to `killedDensity`, for `𝓛` and for `𝓛*`, and the change of the signs
of the amplitude and of the field (§7.1, §8.3). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

variable {η θ : ℝ} {b : Plane → Plane} {U : Set Plane}

private theorem isKilled_aux (hDH : Bg.DriftHolder.Stmt) {α β A C c : ℝ} (hUo : IsOpen U)
    (hθ : 0 ≤ θ) {k : ℝ → Plane → Plane → ℝ≥0∞} (hk : IsFam α β η b k)
    (hP : HasProf η A C c k) (hA : 0 < A) {L : ℕ → ℕ → Plane → Plane → ℝ≥0∞}
    {kk : Plane → Plane → ℝ≥0∞} (hL : IsDouble η θ U k L kk)
    (hM : (∃ h C₁ C₂ j₁, IsMajor η θ U univ k h C₁ C₂ j₁) ∨ (Bornology.IsBounded U ∧
      ∀ R : ℝ, ∃ h C₁ C₂ j₁, IsMajor η θ U (Metric.ball 0 R) k h C₁ C₂ j₁)) :
    IsKilled α β η θ b U kk where
  isOpen := hUo
  drift_meas := hk.drift_meas
  drift_le := hk.drift_le
  meas := hL.measurable
  sol := by
    intro W hW g hgm hg0 hg2 hgW
    have key : ∃ h C₁ C₂ j₁, IsMajor η θ U W k h C₁ C₂ j₁ := by
      rcases hM with ⟨h, C₁, C₂, j₁, h1⟩ | ⟨hUb, h1⟩
      · exact ⟨h, C₁, C₂, j₁, h1.mono (subset_univ W)⟩
      · rcases hW with rfl | ⟨R, rfl⟩
        · obtain ⟨R, hR⟩ := hUb.subset_ball (0 : Plane)
          obtain ⟨h, C₁, C₂, j₁, h2⟩ := h1 R
          exact ⟨h, C₁, C₂, j₁, h2.mono hR⟩
        · exact h1 R
    obtain ⟨h, C₁, C₂, j₁, h1⟩ := key
    exact hk.exists_killed hDH (hP.isLocal hA hθ) hθ hUo hL h1 hgm hg0 hg2 hgW

/-- The kernel of the statements gives the solutions, in both orders of the variables. -/
theorem isKilled (hB : IsBorn η b) (hUo : IsOpen U)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) :
    IsKilled 0 η η θ b U (killedDensity U η b θ) ∧
      IsKilled η 0 η θ b U (fun y x => killedDensity U η b θ x y) := by
  have hη := hB.eta_nonneg
  have hK := Resolvent.Kernel.proof
  have hDH := Bg.DriftHolder.proof
  have hθ0 : 0 ≤ θ := hθ.elim le_of_lt And.left
  have hL := isDouble hB hθ0 U
  have hL' := hL.flip fun j hj =>
    hB.meas _ hj (by unfold rate; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hk := hB.isFam hDH
  have hk' := hB.isFam_flip hDH
  rcases hθ with hθ | ⟨-, hUb⟩
  · have hs := Real.sqrt_pos.2 hθ
    obtain ⟨C, c, h⟩ := exists_hasProf hK (η / √θ + 1)
    obtain ⟨h1, h2⟩ := h η b hη hB.drift_meas hB.drift_le hB.meas
    have hA : 0 < η / √θ + 1 := by positivity
    have hA' : η ≤ (η / √θ + 1) * √θ := by
      rw [add_mul, div_mul_cancel₀ _ hs.ne']
      linarith
    obtain ⟨m, C₁, C₂, hm⟩ := h1.isMajor hk hθ hA' U
    obtain ⟨m', C₁', C₂', hm'⟩ := h2.isMajor hk' hθ hA' U
    exact ⟨isKilled_aux hDH hUo hθ0 hk h1 hA hL (.inl ⟨m, C₁, C₂, 0, hm⟩),
      isKilled_aux hDH hUo hθ0 hk' h2 hA hL' (.inl ⟨m', C₁', C₂', 0, hm'⟩)⟩
  · obtain ⟨C, c, h⟩ := exists_hasProf hK 1
    obtain ⟨h1, h2⟩ := h η b hη hB.drift_meas hB.drift_le hB.meas
    exact ⟨isKilled_aux hDH hUo hθ0 hk h1 one_pos hL
        (.inr ⟨hUb, fun R => (isMajor_ball hK hDH hB hθ0 hUb R).1⟩),
      isKilled_aux hDH hUo hθ0 hk' h2 one_pos hL'
        (.inr ⟨hUb, fun R => (isMajor_ball hK hDH hB hθ0 hUb R).2⟩)⟩

/-! ### The sign of the amplitude -/

theorem bornTerm_neg (η : ℝ) (b : Plane → Plane) (θ : ℝ) (n : ℕ) :
    bornTerm (-η) (-b) θ n = bornTerm η b θ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [bornTerm, ih, Pi.neg_apply, inner_neg_left, neg_mul_neg]

theorem killedDensity_neg (U : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ) :
    killedDensity U (-η) (-b) θ = killedDensity U η b θ := by
  have h1 : bornDensity (-η) (-b) = bornDensity η b := by
    funext θ x y
    simp only [bornDensity, bornTerm_neg]
  funext x y
  simp only [killedDensity, neg_sq, observedDensity_eq, h1]

theorem Eqn.neg_iff {V : Set Plane} {α β : ℝ} {μ f u : Plane → ℝ} {g p : Plane → Plane} :
    Eqn V (-α) (-β) (-b) μ f g u p ↔ Eqn V α β b μ f g u p := by
  simp only [Eqn, Pi.neg_apply, smul_neg, neg_mul, neg_smul, neg_neg, inner_neg_left, mul_neg]

/-- A reduction to `η ≥ 0`. -/
theorem exists_nonneg (η : ℝ) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ (ζ : ℝ) (e : Plane → Plane), 0 ≤ ζ ∧ ζ = |η| ∧ Measurable e ∧ (∀ x, ‖e x‖ ≤ 1) ∧
      (∀ U θ, killedDensity U ζ e θ = killedDensity U η b θ) ∧
      (∀ (V : Set Plane) (μ f u : Plane → ℝ) (g p : Plane → Plane),
        (Eqn V 0 ζ e μ f g u p ↔ Eqn V 0 η b μ f g u p) ∧
        (Eqn V ζ 0 e μ f g u p ↔ Eqn V η 0 b μ f g u p)) := by
  rcases le_total 0 η with h | h
  · exact ⟨η, b, h, (abs_of_nonneg h).symm, hb, hb1, fun _ _ => rfl, fun _ _ _ _ _ _ =>
      ⟨Iff.rfl, Iff.rfl⟩⟩
  · refine ⟨-η, -b, by linarith, (abs_of_nonpos h).symm, hb.neg, fun x => by simpa using hb1 x,
      fun U θ => killedDensity_neg U η b θ, fun V μ f u g p => ⟨?_, ?_⟩⟩
    · simpa using Eqn.neg_iff (V := V) (α := 0) (β := η) (b := b) (μ := μ) (f := f) (u := u)
        (g := g) (p := p)
    · simpa using Eqn.neg_iff (V := V) (α := η) (β := 0) (b := b) (μ := μ) (f := f) (u := u)
        (g := g) (p := p)

/-- The kernel gives the solutions, for every real amplitude. -/
theorem isKilled_real (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hUo : IsOpen U)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) :
    IsKilled 0 η |η| θ b U (killedDensity U η b θ) ∧
      IsKilled η 0 |η| θ b U (fun y x => killedDensity U η b θ x y) := by
  obtain ⟨ζ, e, hζ, hζη, he, he1, hker, hE⟩ := exists_nonneg η hb hb1
  obtain ⟨h1, h2⟩ := isKilled (isBorn hζ he he1) hUo hθ
  rw [hker] at h1
  simp only [hker] at h2
  rw [← hζη]
  refine ⟨⟨hUo, hb, hb1, h1.meas, fun W hW g h3 h4 h5 h6 => ?_⟩,
    ⟨hUo, hb, hb1, h2.meas, fun W hW g h3 h4 h5 h6 => ?_⟩⟩
  · obtain ⟨v, p, a1, a2, a3, a4, a5, a6⟩ := h1.sol W hW g h3 h4 h5 h6
    exact ⟨v, p, a1, a2, a3, a4, a5, (hE _ _ _ _ _ _).1.1 a6⟩
  · obtain ⟨v, p, a1, a2, a3, a4, a5, a6⟩ := h2.sol W hW g h3 h4 h5 h6
    exact ⟨v, p, a1, a2, a3, a4, a5, (hE _ _ _ _ _ _).2.1 a6⟩

/-- `killedSol` as an integral against the kernel. -/
theorem integrable_killedGreen_iff (hk : Measurable (Function.uncurry (killedDensity U η b θ)))
    {x : Plane} (hx : ∀ᵐ y, killedDensity U η b θ x y ≠ ∞) (f : Plane → ℝ) :
    (Integrable f (killedGreen U η b θ x) ↔
      Integrable fun y => (killedDensity U η b θ x y).toReal * f y) ∧
    killedSol U η b θ f x = ∫ y, (killedDensity U η b θ x y).toReal * f y := by
  have hm : Measurable (killedDensity U η b θ x) := hk.of_uncurry_left
  have ht : ∀ᵐ y, killedDensity U η b θ x y < ∞ := hx.mono fun y hy => hy.lt_top
  constructor
  · exact integrable_withDensity_iff_integrable_smul' hm ht
  · exact integral_withDensity_eq_integral_toReal_smul hm ht f

end PlanarDrift.KilledAux
