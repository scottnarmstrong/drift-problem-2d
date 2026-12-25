module

public import PlanarDrift.Proofs.Bg.FracNorms.Mul
public import PlanarDrift.Proofs.Excess.Transfer.Pairing
public import PlanarDrift.Proofs.Excess.Transfer.Tools
public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic

/-! Products for Step 2 and Step 3 of Lemma 12.3: the quotient of a function of order `9/10` by
`χ`, the second bound of (12.11), §12.3; averages of products; energies for two
densities. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.TransferPf

open FracNorms

variable {z : Plane} {l : ℝ}

/-- The quotient of two functions which are constant on the cells of generation `i`. -/
lemma cellMean_div_cellMean (hl : 0 < l) (i : ℕ) (f g : Plane → ℝ) :
    cellMean z l i (fun x => cellMean z l i f x / cellMean z l i g x) =
      fun x => cellMean z l i f x / cellMean z l i g x := by
  have hC := Bg.Cells.proof
  funext x
  by_cases hx : ∃ K, x ∈ cell z l i K
  · obtain ⟨K, hK⟩ := hx
    rw [cellMean_of_mem hC hl hK, setAverage_eq, setIntegral_congr_fun (measurableSet_cell i K)
      (g := fun _ => cellMean z l i f x / cellMean z l i g x) fun y hy => by
        simp only [cellMean_of_mem hC hl hK, cellMean_of_mem hC hl hy], ← setAverage_eq]
    exact setAverage_const (Spaces.volume_openSquare_ne_zero _ (by positivity))
      (Spaces.volume_openSquare_ne_top _ _) _
  · have h0 : ∀ H : Plane → ℝ, cellMean z l i H x = 0 := fun H =>
      Finset.sum_eq_zero fun K _ => indicator_of_notMem (fun h => hx ⟨K, h⟩) _
    simp [h0]

/-- The averages over the cells have the lower bound of the function. -/
lemma le_cellMean (hl : 0 < l) (i : ℕ) {g : Plane → ℝ} {c : ℝ}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) (h : ∀ x ∈ openSquare z l, c ≤ g x) :
    ∀ᵐ x ∂volume.restrict (openSquare z l), c ≤ cellMean z l i g x := by
  have := Spaces.isFiniteMeasure_openSquare z l
  filter_upwards [NormsGrid.ae_mem_iUnion_cells (z := z) hl i] with x hx
  obtain ⟨K, hK⟩ := mem_iUnion.1 hx
  have hsub := FracNorms.cell_subset Bg.Cells.proof hl i K (z := z)
  have hi : 0 < l / 3 ^ i := by positivity
  rw [NormsGrid.cellMean_of_mem hl g hK]
  have h1 : ⨍ _y in cell z l i K, c ≤ ⨍ y in cell z l i K, g y := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ (measurableSet_cell i K)
      fun y hy => h y (hsub hy)) (by positivity)
    · exact integrableOn_const (Spaces.volume_openSquare_ne_top _ _)
    · exact (hg.integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h2 : ⨍ _y in cell z l i K, c = c := setAverage_const
    (Spaces.volume_openSquare_ne_zero _ hi) (Spaces.volume_openSquare_ne_top _ _) c
  rwa [h2] at h1

/-- (12.11), §12.3, for the quotient `φ/χ`. -/
lemma exists_quot_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ) (φ χ : Plane → ℝ)
    (p q : Plane → Plane), 0 < l → IsH1 (openSquare z l) φ p → IsH1 (openSquare z l) χ q →
    (∀ x ∈ openSquare z l, 1 / 2 ≤ χ x) → funNorm (1 / 10) z l χ q ≤ ENNReal.ofReal 3 →
    posNorm (1 / 10) z l (fun x => φ x / χ x) ≤ ENNReal.ofReal C * funNorm (1 / 10) z l φ p := by
  obtain ⟨K, hK0, hK⟩ := exists_L4_bounds Bg.Cells.proof Bg.CellMean.proof
    Bg.MultiscalePoincare.proof
  obtain ⟨R, hR0, hR⟩ := exists_posNorm_le_of_rate (s := 1 / 10) (t := 2 / 5) (by norm_num)
  refine ⟨R * (2 * K + 12 * K ^ 2), by positivity, ?_⟩
  intro z l φ χ p q hl hφ hχ hχ1 hχ3
  have hP := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  obtain ⟨a1, b1⟩ := hK z l φ p hl hφ
  obtain ⟨-, b2⟩ := hK z l χ q hl hχ
  set N := funNorm (1 / 10) z l φ p with hN
  have hNt : N ≠ ∞ := Norms.funNorm_ne_top hl _ hφ
  have hL : ∀ {f : Plane → ℝ}, MemLp f 2 (volume.restrict (openSquare z l)) →
      AEStronglyMeasurable f (squareMeasure z l) := fun h =>
    ((Norms.memLp_squareMeasure_iff hl).2 h).aestronglyMeasurable
  have mc : ∀ i (f : Plane → ℝ), AEStronglyMeasurable (cellMean z l i f) (squareMeasure z l) :=
    fun i f => (NormsGrid.stronglyMeasurable_cellMean z l i f).aestronglyMeasurable
  have m1 := hL hφ.memLp
  have m2 := hL hχ.memLp
  have ae1 : ∀ᵐ x ∂squareMeasure z l, 1 / 2 ≤ χ x := Norms.ae_squareMeasure
    ((ae_restrict_mem hm).mono hχ1)
  have ae2 : ∀ i, ∀ᵐ x ∂squareMeasure z l, 1 / 2 ≤ cellMean z l i χ x := fun i =>
    Norms.ae_squareMeasure (le_cellMean hl i hχ.memLp hχ1)
  have key : ∀ {f g : Plane → ℝ}, AEStronglyMeasurable f (squareMeasure z l) →
      AEStronglyMeasurable g (squareMeasure z l) → (∀ᵐ x ∂squareMeasure z l, 1 / 2 ≤ g x) →
      avgNorm 2 z l (fun x => f x / g x) ≤ ENNReal.ofReal 2 * avgNorm 4 z l f := by
    intro f g hf hg h
    have h1 : avgNorm 2 z l (fun x => f x / g x) ≤ ENNReal.ofReal 2 * avgNorm 2 z l f := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf.aemeasurable.div
        hg.aemeasurable).aestronglyMeasurable (h.mono fun x hx => ?_) 2
      rw [Pi.div_apply, norm_div, div_eq_mul_inv, mul_comm]
      gcongr
      rw [Real.norm_of_nonneg (by linarith)]
      exact inv_le_of_inv_le₀ two_pos (by linarith)
    exact h1.trans (by gcongr; exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  set T := ENNReal.ofReal (2 * K + 12 * K ^ 2) * N with hT
  have hTt : T ≠ ∞ := by finiteness
  have hKT : ENNReal.ofReal 2 * (ENNReal.ofReal K * N) ≤ T := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, hT]
    gcongr
    nlinarith [sq_nonneg K]
  have hH : avgNorm 2 z l (fun x => φ x / χ x) ≤ T := (key m1 m2 ae1).trans (by
    refine le_trans ?_ hKT; gcongr)
  have hc : ∀ i, avgNorm 2 z l (fun x => cellMean z l i φ x / cellMean z l i χ x) ≤ T :=
    fun i => (key (mc i φ) (mc i χ) (ae2 i)).trans (by
      refine le_trans ?_ hKT; gcongr; exact (b1 i).1)
  have hMem : ∀ {f : Plane → ℝ}, avgNorm 2 z l f ≤ T →
      MemLp f 2 (volume.restrict (openSquare z l)) := fun h =>
    (Norms.memLp_squareMeasure_iff hl).1 (h.trans_lt hTt.lt_top)
  refine (hR ℝ z l _ T hH fun i => ?_).trans (le_of_eq ?_)
  · refine (avgNorm_sub_cellMean_le_sub Bg.Cells.proof Bg.CellMean.proof hl i (hMem hH)
      (hMem (hc i)) (cellMean_div_cellMean hl i φ χ)).trans ?_
    set A : Plane → ℝ := fun x => (φ x - cellMean z l i φ x) / χ x
    set B : Plane → ℝ := fun x => cellMean z l i φ x * (χ x - cellMean z l i χ x)
    have mB : AEStronglyMeasurable B (squareMeasure z l) := (mc i φ).mul (m2.sub (mc i χ))
    have mA : AEStronglyMeasurable A (squareMeasure z l) :=
      ((m1.sub (mc i φ)).aemeasurable.div m2.aemeasurable).aestronglyMeasurable
    set B' : Plane → ℝ := fun x => B x / (χ x * cellMean z l i χ x)
    have mB' : AEStronglyMeasurable B' (squareMeasure z l) :=
      (mB.aemeasurable.div (m2.mul (mc i χ)).aemeasurable).aestronglyMeasurable
    have e : (fun x => φ x / χ x - cellMean z l i φ x / cellMean z l i χ x)
        =ᵐ[squareMeasure z l] A - B' := by
      filter_upwards [ae1, ae2 i] with x h1 h2
      have h1' : χ x ≠ 0 := by linarith
      have h2' : cellMean z l i χ x ≠ 0 := by linarith
      simp only [Pi.sub_apply, A, B', B]
      field_simp
      ring
    have k1 : avgNorm 2 z l A ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((3 : ℝ) ^ (-(2 / 5 * i : ℝ))) *
        (ENNReal.ofReal K * N)) := (key (m1.sub (mc i φ)) m2 ae1).trans (by
      gcongr; exact (b1 i).2)
    have k2 : avgNorm 2 z l B' ≤ ENNReal.ofReal 4 * avgNorm 2 z l B := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul mB' ?_ 2
      filter_upwards [ae1, ae2 i] with x h1 h2
      rw [norm_div, div_eq_mul_inv, mul_comm]
      gcongr
      have h3 : 1 / 4 ≤ χ x * cellMean z l i χ x := by nlinarith
      rw [Real.norm_of_nonneg (by linarith)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have k3 : avgNorm 2 z l B ≤ ENNReal.ofReal K * N * (ENNReal.ofReal ((3 : ℝ) ^
        (-(2 / 5 * i : ℝ))) * (ENNReal.ofReal K * ENNReal.ofReal 3)) :=
      (avgNorm_mul_le (mc i φ) (m2.sub (mc i χ))).trans (mul_le_mul' (b1 i).1
        ((b2 i).2.trans (by gcongr)))
    calc avgNorm 2 z l (fun x => φ x / χ x - cellMean z l i φ x / cellMean z l i χ x)
        = eLpNorm (A - B') 2 (squareMeasure z l) := eLpNorm_congr_ae e
      _ ≤ avgNorm 2 z l A + avgNorm 2 z l B' := eLpNorm_sub_le one_le_two
      _ ≤ _ := add_le_add k1 (k2.trans (mul_le_mul_right k3 _))
      _ = ENNReal.ofReal ((3 : ℝ) ^ (-(2 / 5 * i : ℝ))) * T := by
        rw [hT, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hK0.le,
          show (12 : ℝ) = 4 * 3 by norm_num, ENNReal.ofReal_mul (by norm_num)]
        ring
  · rw [hT, ENNReal.ofReal_mul hR0.le, mul_assoc]

/-- The average of a product, from the pairing of the orders `1/10` and `-1/10`. -/
lemma exists_average_mul : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l a b : ℝ) (f : Plane → ℝ)
    (G : Plane → Plane), 0 < l → 0 ≤ a → 0 ≤ b →
    MemLp (fun x => f x • G x) 2 (volume.restrict (openSquare z l)) →
    posNorm (1 / 10) z l f ≤ ENNReal.ofReal b → negNorm (1 / 10) z l G ≤ ENNReal.ofReal a →
    ‖⨍ x in openSquare z l, f x • G x‖ ≤ C * (a * b) := by
  obtain ⟨C, hC, H⟩ := exists_product (s := 1 / 10) (α := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl
  refine ⟨C * 2, by positivity, ?_⟩
  intro z l a b f G hl ha hb hm hf hG
  have := Spaces.isFiniteMeasure_openSquare z l
  refine norm_le_of_inner (by positivity) fun p => ?_
  have h1 : holderNorm 1 z l (fun _ => p) ≤ ENNReal.ofReal (2 * ‖p‖) :=
    holder_of_bounds one_pos hl (norm_nonneg p) (fun _ _ => le_rfl) fun x _ y _ => by
      rw [sub_self, norm_zero, Real.rpow_one]; positivity
  have h2 : posNorm (1 / 10) z l (fun x => f x • p) ≤ ENNReal.ofReal (C * (2 * ‖p‖) * b) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact ((H z l (2 * ‖p‖) hl).2 _ h1 f).trans (by gcongr)
  have h3 := pairing_abs hl ha (by positivity) hG h2
  have h4 : ⨍ x in openSquare z l, ⟪G x, f x • p⟫ = ⟪⨍ x in openSquare z l, f x • G x, p⟫ := by
    rw [real_inner_comm, ← FluxDefect.avg_inner p (hm.integrable one_le_two)]
    refine FluxDefect.avg_congr (.of_forall fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm]
  rw [h4] at h3
  exact h3.trans (le_of_eq (by ring))

/-- Energies for two densities with a bounded quotient. -/
lemma energyNorm_le_two {U : Set Plane} {ρ k ρ' k' : Plane → ℝ} (h : IsCoeff U ρ k)
    (h' : IsCoeff U ρ' k') (hle : ∀ᵐ x ∂volume.restrict U, ρ x ≤ 4 * ρ' x) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) : energyNorm U ρ p ≤ 2 * energyNorm U ρ' p := by
  have h1 : ∫ x in U, ρ x * ‖p x‖ ^ 2 ≤ 2 ^ 2 * ∫ x in U, ρ' x * ‖p x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (FluxDefect.integrable_rho_sq h hp)
      ((FluxDefect.integrable_rho_sq h' hp).const_mul _) (hle.mono fun x hx => ?_)
    have := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖p x‖)
    linarith
  rw [energyNorm, energyNorm]
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

end PlanarDrift.TransferPf
