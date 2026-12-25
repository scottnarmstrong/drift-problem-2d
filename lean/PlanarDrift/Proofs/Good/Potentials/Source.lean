module

public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Good.AssemblyMass

/-! Tools for the targets of `Statements/Good/Potentials.lean` (§8.2, §8.3): the norm of
a right side `∇·g + q` as an inequality for all functions in `H¹₀(□)`, its restriction to a smaller
square, and the two bounds of a gauged square in units of the side. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

variable {z : Plane} {l s Y : ℝ}

theorem source_smul (g : Plane → Plane) (q : Plane → ℝ) (c : ℝ) (φ : Plane → ℝ)
    (r : Plane → Plane) : source z l g q (c • φ) (c • r) = c * source z l g q φ r := by
  simp only [source]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
  ring

/-- A right side with a bounded norm, tested with any function in `H¹₀(□)`. -/
theorem source_le (hl : 0 < l) (hY : 0 ≤ Y) {g : Plane → Plane} {q : Plane → ℝ}
    (h : sourceNorm s z l (source z l g q) ≤ ENNReal.ofReal Y) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) :
    ∫ x in openSquare z l, (q x * φ x - ⟪g x, r x⟫) ≤ Y * (funNorm s z l φ r).toReal :=
  le_of_sourceNorm_le hl hY (source_smul g q) h hφ

theorem sourceNorm_le (hY : 0 ≤ Y) {L : (Plane → ℝ) → (Plane → Plane) → ℝ}
    (h : ∀ φ r, IsH10 (openSquare z l) φ r → L φ r ≤ Y * (funNorm s z l φ r).toReal) :
    sourceNorm s z l L ≤ ENNReal.ofReal Y := by
  refine iSup₂_le fun φ r => iSup₂_le fun hφ h1 => ENNReal.ofReal_le_ofReal ((h φ r hφ).trans ?_)
  refine mul_le_of_le_one_right hY ?_
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1

/-- The residual of a gauged square in units of the side. -/
theorem holderNorm_residual {η σ r δ : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsGaugedSquare η b ρ k e σ r δ z l) :
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal (δ / l) := by
  have hl := h.side_pos
  have h1 : ENNReal.ofReal l * holderNorm (1 / 8) z l e ≤ ENNReal.ofReal δ := by
    refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) h.residual
    nlinarith [sq_nonneg (r / l)]
  rw [ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (.inl (by simpa using hl))
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1

/-- The excess of a gauged square. -/
theorem excess_square {η σ r δ : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsGaugedSquare η b ρ k e σ r δ z l) : excess z l ρ k σ ≤ ENNReal.ofReal δ := by
  simpa [div_self h.side_pos.ne'] using h.excess z l h.side_pos Subset.rfl

/-- A right side in a square with a comparable side in a larger square: the extension by zero of a
test function is bounded. -/
theorem exists_source_restrict {s m : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l l' Y : ℝ), 0 < l' → l' ≤ l → l ≤ m * l' → 0 ≤ Y →
      ∀ q : Plane → ℝ, sourceNorm s z l (source z l 0 q) ≤ ENNReal.ofReal Y →
      sourceNorm s z l' (source z l' 0 q) ≤ ENNReal.ofReal (C * Y) := by
  obtain ⟨C, hC, H⟩ := TK.GridChange.proof s m hs hs' hm
  refine ⟨m * C + m, by positivity, fun z l l' Y hl' hll hlm hY q hq => ?_⟩
  have hl : 0 < l := hl'.trans_le hll
  have hsub : openSquare z l' ⊆ openSquare z l := openSquare_mono z hll
  refine sourceNorm_le (by positivity) fun φ r hφ => ?_
  have hφ' := hφ.extend (isOpen_openSquare z l') (isOpen_openSquare z l) hsub
  have h1 := source_le hl hY hq hφ'
  have hm' := (isOpen_openSquare z l').measurableSet
  have e1 : ∫ x in openSquare z l, (q x * (openSquare z l').indicator φ x -
      ⟪(0 : Plane → Plane) x, (openSquare z l').indicator r x⟫) =
      ∫ x in openSquare z l', (q x * φ x - ⟪(0 : Plane → Plane) x, r x⟫) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_openSquare z l).measurableSet hsub fun x hx => ?_).trans
      (setIntegral_congr_fun hm' fun x hx => ?_)
    · simp [indicator_of_notMem hx.2]
    · simp [indicator_of_mem hx]
  rw [e1] at h1
  have h2 : funNorm s z l ((openSquare z l').indicator φ) ((openSquare z l').indicator r) ≤
      ENNReal.ofReal (m * C + m) * funNorm s z l' φ r := by
    have a1 : avgNorm 2 z l ((openSquare z l').indicator φ) ≤
        ENNReal.ofReal 1 * avgNorm 2 z l' φ := by
      refine (NormsGrid.avgNorm_indicator_le hl' hl hφ.memLp.aestronglyMeasurable).trans ?_
      gcongr
      rwa [div_le_one hl]
    have a2 := (H Plane z z l' l hl' hl (hll.trans (le_mul_of_one_le_left hl.le hm)) hlm r).2
    unfold funNorm
    rw [mul_add]
    refine add_le_add (a1.trans ?_) ?_
    · gcongr
      nlinarith
    · calc _ ≤ ENNReal.ofReal (m * l') * (ENNReal.ofReal C * negNorm s z l' r) := by gcongr
        _ = ENNReal.ofReal (m * C) * (ENNReal.ofReal l' * negNorm s z l' r) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        _ ≤ _ := by gcongr; linarith
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (funNorm_ne_top hl' s hφ.toIsH1)) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  exact h1.trans ((mul_le_mul_of_nonneg_left h3 hY).trans_eq (by ring))

end GoodPot

end PlanarDrift
