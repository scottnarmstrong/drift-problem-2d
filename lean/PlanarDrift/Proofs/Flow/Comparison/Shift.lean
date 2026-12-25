module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Proofs.Model.Resolvent.Affine
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Flow.Series.Weights

/-! Stationarity in the proof of Proposition 7.13, §7.7: the fields of the diffusion and of
the modified operators at the cell `□_z` are those at `□_0` for the shifted drift. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowSeries (latticePoint_add)

namespace PlanarDrift.FlowComparison

theorem latticePoint_zero : latticePoint 0 = 0 := by
  ext i; simp [latticePoint]

theorem shift_shift (z w : Plane) (b : Drift) :
    Drift.shift w (Drift.shift z b) = Drift.shift (w + z) b := by
  refine Drift.ext_ae ?_
  have h := (measurePreserving_add_right (volume : Measure Plane) w).quasiMeasurePreserving.ae
    (Drift.shift_ae_eq (b := b) z)
  filter_upwards [Drift.shift_ae_eq (b := Drift.shift z b) w, Drift.shift_ae_eq (b := b) (w + z), h]
    with x h1 h2 h3
  rw [h1, h2, h3, add_assoc]

theorem correctionAt_shift {ℓ : ℕ} (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift)
    (z w : Fin 2 → ℤ) :
    correctionAt D (Drift.shift (latticePoint z) b) w = correctionAt D b (w + z) := by
  rw [correctionAt, correctionAt, shift_shift, latticePoint_add]

theorem seriesTerm_shift {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace)
    (z : Fin 2 → ℤ) (m : ℕ) (w : Fin 2 → ℤ) :
    seriesTerm γ R (fun x => D (x + z)) (fun x => q (x + z)) m w =
      seriesTerm γ R D q m (w + z) := by
  induction m generalizing w with
  | zero =>
    simp only [seriesTerm]
    rw [← (Equiv.addRight z).tsum_eq fun z' => R (w + z - z') (q z')]
    simp
  | succ m ih =>
    simp only [seriesTerm, ih]
    rw [← (Equiv.addRight z).tsum_eq fun z' => R (w + z - z') (D z' (seriesTerm γ R D q m z'))]
    simp

theorem linearField_shift {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (i : Fin 2) (b : Drift) (z : Fin 2 → ℤ) :
    linearField K R D i (Drift.shift (latticePoint z) b) 0 = linearField K R D i b z := by
  have h : correctionAt D (Drift.shift (latticePoint z) b) = fun w => correctionAt D b (w + z) :=
    funext (correctionAt_shift D b z)
  simp only [linearField, seriesSum, h]
  refine tsum_congr fun m => ?_
  rw [seriesTerm_shift _ R (correctionAt D b)
    (fun z' => correctionAt D b z' (LocalSpace.coord ℓ i)) z m 0, zero_add]

theorem resolventLaw_shift (a : ℝ) {K : ℝ} (hK : 0 < K) (b : Drift) (z x : Plane) :
    resolventLaw a b K (z + x) = (resolventLaw a (Drift.shift z b) K x).map fun y => z + y := by
  have h := (Resolvent.Affine.proof a K 1 b (fun y => b (z + y)) (.refl ℝ Plane) z hK one_pos
    b.measurable_coe b.norm_value_le (by ext1 y; rw [one_smul]; rfl)).2 x
  have h1 : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    filter_upwards [Drift.shift_ae_eq (b := b) z] with y hy
    rw [hy, add_comm]
  rw [resolventLaw_congr h1]
  simpa using h

/-- The integral of the displacement over a cell. -/
@[expose] noncomputable def cellMean₀ (a K : ℝ) (i : Fin 2) (z : Plane) (b : Drift) : ℝ :=
  ∫ x in openSquare z 1, (x i - resolventMean a b K (fun y => y i) x)

theorem cellMean₀_shift (a : ℝ) {K : ℝ} (hK : 0 < K)
    (hp : ∀ (b : Drift) x, IsProbabilityMeasure (resolventLaw a b K x))
    (hi : ∀ (b : Drift) x (i : Fin 2), Integrable (fun y : Plane => y i) (resolventLaw a b K x))
    (i : Fin 2) (z : Plane) (b : Drift) :
    cellMean₀ a K i z b = cellMean₀ a K i 0 (Drift.shift z b) := by
  have e : (fun x : Plane => z + x) ⁻¹' openSquare z 1 = openSquare 0 1 := by
    ext x; simp [openSquare]
  have h := (measurePreserving_add_left (volume : Measure Plane) z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z) (fun x => x i - resolventMean a b K (fun y => y i) x)
    (openSquare z 1)
  rw [e] at h
  rw [cellMean₀, cellMean₀, ← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hc : Measurable fun y : Plane => z + y := measurable_const_add z
  have := hp (Drift.shift z b) x
  simp only [resolventMean]
  have hm : ∫ y : Plane, y i ∂((resolventLaw a (Drift.shift z b) K x).map fun y => z + y) =
      ∫ y, (z + y) i ∂(resolventLaw a (Drift.shift z b) K x) :=
    integral_map hc.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  rw [resolventLaw_shift a hK, hm]
  simp only [PiLp.add_apply]
  rw [integral_add (integrable_const _) (hi _ x i)]
  simp

end PlanarDrift.FlowComparison

end
