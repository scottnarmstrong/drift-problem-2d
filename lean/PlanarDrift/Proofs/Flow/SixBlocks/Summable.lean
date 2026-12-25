module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Proofs.Flow.Diffusivity.Terms
public import PlanarDrift.Proofs.Flow.Clusters.Sums

/-! For `Flow.FiveBlocks.Stmt`, `Flow.SixBlocks.Stmt`, `Flow.BlocksMixed.Stmt` and
`Flow.BlocksShort.Stmt` (§7.6): the expectation `𝔼'` of a chain with any number of corrections
for a division `c` into blocks, as an operator `meanBlocks`; its weighted bound; and the absolute
convergence of the sum over the positions in `diffusivityBlocks`, for every `m` and every `c`.

The hypotheses are `Cor μ ℓ A D` (from `Cor.of`) and `Level G K ℓ Rm T` (from `exists_levels`, with
`Rm = lawBond μ K R D` and `T = ∫ d, D d ∂μ`), as in `Flow/Diffusivity/Terms.lean`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowDiff

variable {κ : Type*} [Fintype κ] {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ}
  {D : Drift → Oper ℓ} {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The expectation of a chain with the first point `0`, if the correction number `j` belongs to
the block `c j` and the drifts of the blocks are independent copies. -/
@[expose] noncomputable def meanBlocks (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) {m : ℕ} (c : Fin (m + 1) → κ)
    (p : Fin m → Fin 2 → ℤ) : Oper ℓ :=
  ∫ b : κ → Drift, chainAt (fun j => centredAt μ D (b (c j))) (fun _ => Rm)
    (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) ∂(Measure.pi fun _ => μ)

/-- The weight of a configuration: `1 + |z_m|` times the product of the weights of the bonds. -/
@[expose] noncomputable def chainWeight (K : ℝ) (ℓ : ℕ) {m : ℕ} (p : Fin m → Fin 2 → ℤ) : ℝ :=
  (1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
    bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)

theorem chainWeight_nonneg (K : ℝ) (ℓ : ℕ) {m : ℕ} (p : Fin m → Fin 2 → ℤ) :
    0 ≤ chainWeight K ℓ p := mul_nonneg (by positivity) (bondProd_nonneg _ _ _ _)

/-- The weights are summable over all positions. -/
theorem summable_chainWeight (hK : 1 ≤ K) (hℓ : 1 ≤ ℓ) (m : ℕ) :
    Summable (chainWeight K ℓ : (Fin m → Fin 2 → ℤ) → ℝ) := by
  obtain ⟨C, hC⟩ := Flow.ClusterAll.proof (1 / 10) (by norm_num)
  exact (summable_of_ofReal (chainWeight_nonneg K ℓ) (by positivity) (hC m 0 K ℓ hK hℓ).2).1

omit [IsProbabilityMeasure μ] [Fintype κ] in
theorem measurable_blocks (hc : Cor μ ℓ A D) {m : ℕ} (c : Fin (m + 1) → κ)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    StronglyMeasurable fun b : κ → Drift => chainAt (fun j => centredAt μ D (b (c j))) β z :=
  measurable_chain m (fun (b : κ → Drift) j => centredAt μ D (b (c j)) (z j)) _
    fun j => (hc.meas (z j)).comp_measurable (measurable_pi_apply (c j))

theorem integrable_blocks (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (c : Fin (m + 1) → κ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    Integrable (fun b : κ → Drift => chainAt (fun j => centredAt μ D (b (c j))) (fun _ => Rm) z)
      (Measure.pi fun _ => μ) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  exact integrable_of_oscBd (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (measurable_blocks hc c _ z) fun b =>
      oscBd_chainAt h hA (fun _ z => hc.bound _ z) _

/-- The bound (7.16) for the expectation `𝔼'` of a chain. -/
theorem oscBd_meanBlocks (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (c : Fin (m + 1) → κ) (p : Fin m → Fin 2 → ℤ) : OscBd (meanBlocks μ D Rm c p)
      ((2 * A) ^ (m + 1) * (G ^ m * bondProd (Bg.weight 1 (1 / 10) (K + ℓ))
        (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  exact OscBd.integral (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (measurable_blocks hc c _ _) fun b =>
      oscBd_chainAt h hA (fun _ z => hc.bound _ z) _

/-- The expectation `𝔼'` and the functional commute. -/
theorem integral_second_blocks (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (c : Fin (m + 1) → κ) (p : Fin m → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    ∫ b : κ → Drift, secondMoment K Rm T (chainAt (fun j => centredAt μ D (b (c j))) (fun _ => Rm)
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) w ∂(Measure.pi fun _ => μ) =
        secondMoment K Rm T (meanBlocks μ D Rm c p) w := by
  obtain ⟨Φ, hΦ⟩ := h.exists_second w
  simp only [← hΦ]
  exact Φ.integral_comp_comm (integrable_blocks hc h c _)

theorem diffusivityBlocks_eq (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ)) {m : ℕ}
    (c : Fin (m + 1) → κ) : diffusivityBlocks μ K Rm D c =
      ∑' p : Fin m → Fin 2 → ℤ, secondMoment K Rm (∫ d, D d ∂μ) (meanBlocks μ D Rm c p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) :=
  tsum_congr fun p => integral_second_blocks hc h c p _

/-- The weighted bound of the summands of `diffusivityBlocks`. -/
theorem abs_blocks_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (c : Fin (m + 1) → κ) (p : Fin m → Fin 2 → ℤ) :
    |secondMoment K Rm T (meanBlocks μ D Rm c p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))| ≤
      9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) * chainWeight K ℓ p := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine (h.abs_second_le (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (oscBd_meanBlocks hc h c p) _).trans (le_of_eq ?_)
  rw [chainWeight]
  ring

/-- The sum over the positions in `diffusivityBlocks` converges absolutely, for every division. -/
theorem summable_blocks (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (c : Fin (m + 1) → κ) : Summable fun p : Fin m → Fin 2 → ℤ =>
      secondMoment K Rm T (meanBlocks μ D Rm c p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) :=
  .of_norm_bounded ((summable_chainWeight h.length (by have := h.three_le; omega) m).mul_left
    (9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m))) (abs_blocks_le hc h c)

/-- The same for the summands as they are written in `diffusivityBlocks`. -/
theorem summable_diffusivityBlocks (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ)) {m : ℕ}
    (c : Fin (m + 1) → κ) : Summable fun p : Fin m → Fin 2 → ℤ =>
      ∫ b : κ → Drift, secondMoment K Rm (∫ d, D d ∂μ)
        (chainAt (fun j => centredAt μ D (b (c j))) (fun _ => Rm)
          (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂(Measure.pi fun _ => μ) := by
  simpa only [integral_second_blocks hc h] using summable_blocks hc h c

end PlanarDrift.FlowDiff
