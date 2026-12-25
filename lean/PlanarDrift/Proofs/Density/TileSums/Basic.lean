module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Proofs.Closing.Model1
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for the statements of `Statements/Density/Neighbors.lean` on sums over tiles (§9.2):
averages of `log w` over a square and over its tiles, displacements in steps, and independence of
variables which are determined by the drift in separated sets. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift.DensTiles

/-! ### Squares and disks -/

lemma norm_le_of_abs {v : Plane} {c : ℝ} (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ 3 / 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
  have h' : ∀ i, ‖v i‖ ^ 2 ≤ c ^ 2 := fun i => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  nlinarith [h' 0, h' 1, sq_nonneg c]

lemma dist_le_of_mem_square {x z : Plane} {l : ℝ} (hx : x ∈ openSquare z l) :
    dist x z ≤ 3 / 4 * l := by
  rw [dist_eq_norm]
  refine (norm_le_of_abs (c := l / 2) fun i => ?_).trans (by linarith)
  exact (hx i).le

lemma subCentre_mem (z : Plane) {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin 2 → Fin N) :
    subCentre z l N k ∈ openSquare z l := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (k 0).2
  refine Triadic.subSquare_subset z hl.le k fun i => ?_
  rw [sub_self, abs_zero]
  positivity

lemma dist_subCentre_le (z : Plane) {l : ℝ} (hl : 0 < l) {N : ℕ} (k : Fin 2 → Fin N) :
    dist (subCentre z l N k) z ≤ 3 / 4 * l :=
  dist_le_of_mem_square (subCentre_mem z hl k)

lemma subCentre_add_right (z u : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) :
    subCentre (z + u) l N k = subCentre z l N k + u := by
  ext i
  simp only [subCentre, PiLp.add_apply]
  ring

/-! ### Averages of the logarithm -/

lemma continuousOn_log {w : Plane → ℝ} {V : Set Plane} (hw : ContinuousOn w V)
    (h0 : ∀ x ∈ V, 0 < w x) : ContinuousOn (fun x => Real.log (w x)) V :=
  hw.log fun x hx => (h0 x hx).ne'

lemma integrableOn_log {w : Plane → ℝ} {V : Set Plane} (hw : ContinuousOn w V)
    (h0 : ∀ x ∈ V, 0 < w x) {z : Plane} {l : ℝ} (h : closedBall z (3 / 4 * l) ⊆ V) :
    IntegrableOn (fun x => Real.log (w x)) (openSquare z l) :=
  (((continuousOn_log hw h0).mono h).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    fun _ hx => dist_le_of_mem_square hx

/-- The average over a square is the average of the averages over its tiles. -/
lemma logMean_eq_sum {w : Plane → ℝ} {z : Plane} {l : ℝ} (hl : 0 < l) {N : ℕ} (hN : 0 < N)
    (hf : IntegrableOn (fun x => Real.log (w x)) (openSquare z l)) :
    logMean l z w =
      ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N, logMean (l / N) (subCentre z l N k) w := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := fun k : Fin 2 → Fin N => Triadic.subSquare_subset z hl.le k
  have hae : (⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N) : Set Plane) =ᵐ[volume]
      openSquare z l :=
    Filter.EventuallyLE.antisymm (iUnion_subset hs).eventuallyLE
      (ae_le_set.2 (Triadic.volume_subSquares_compl z hl hN))
  have h1 : ∀ k : Fin 2 → Fin N, volume.real (openSquare (subCentre z l N k) (l / N)) =
      (l / N) ^ 2 := fun k => Hoelder.volume_real_openSquare _ (by positivity)
  simp only [logMean, setAverage_eq, smul_eq_mul, h1]
  rw [Hoelder.volume_real_openSquare z hl.le, ← setIntegral_congr_set hae, integral_iUnion_fintype
    (fun k => NormsGrid.measurableSet_openSquare _ _)
        (Triadic.pairwise_disjoint_subSquare z hl.le N)
    fun k => hf.mono_set (hs k), ← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp

lemma abs_average_sum_le {N : ℕ} (hN : 0 < N) {f : (Fin 2 → Fin N) → ℝ} {C : ℝ}
    (h : ∀ k, |f k| ≤ C) : |((N : ℝ) ^ 2)⁻¹ * ∑ k, f k| ≤ C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h k).trans ?_)
  simp

/-- A displacement of a square in `n` steps, each of which is admissible in `D_h`. -/
lemma abs_logMean_sub_le (hS : Density.NeighborSup.Stmt) (hR : Density.SolutionRules.Stmt)
    {η h : ℝ} {b : Drift} {V : Set Plane} {w : Plane → ℝ} (hη : 0 ≤ η) (hh : 0 < h)
    (hV : IsOpen V) (hw : w ∈ posSols η b V) {v : Plane} (hv : ∀ i, |v i| ≤ 1) (y : Plane)
    (n : ℕ) (hsub : ∀ i < n, ball (y + (i * h) • v) (5 * h) ⊆ V) :
    |logMean h y w - logMean h (y + (n * h) • v) w| ≤
      ∑ i ∈ Finset.range n, neighborSup η b h (y + (i * h) • v) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := (hS.1 η h b (y + (n * h) • v) v hη hh b.measurable_coe b.norm_value_le hv).2 w
      ((hR η b b.measurable_coe b.norm_value_le V hV).2.1 _ (hsub n n.lt_succ_self) isOpen_ball
        w hw)
    have e : y + (n * h) • v + h • v = y + (((n + 1 : ℕ) : ℝ) * h) • v := by
      push_cast
      module
    rw [e] at h1
    exact (abs_sub_le _ _ _).trans (add_le_add (ih fun i hi => hsub i (by omega)) h1)

/-! ### Information of the drift in separated sets -/

/-- A real function which is determined by the drift in `U` does not change under the cut-off. -/
lemma apply_cut {U V : Set Plane} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : U ⊆ V)
    {F : Drift → ℝ} (hF : Measurable[Drift.sigma U] F) (b : Drift) :
    F (Drift.cut V b) = F b := by
  obtain ⟨s, -, hs⟩ := hF (measurableSet_singleton (F b))
  have h1 : b ∈ Drift.cut U ⁻¹' s := by rw [hs]; rfl
  have h2 : Drift.cut V b ∈ Drift.cut U ⁻¹' s := by
    rwa [mem_preimage, Drift.cut_cut hU hV h]
  rw [hs] at h2
  exact h2

lemma iIndepFun_of_sigma {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {ι : Type} (V : ι → Set Plane) (hV : ∀ i, IsOpen (V i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, 1 ≤ dist x y) {F : ι → Drift → ℝ}
    (hF : ∀ i, Measurable[Drift.sigma (V i)] (F i)) : iIndepFun F μ :=
  (Drift.Independent.proof μ Q hμ ι V hV hsep).2 (fun _ => ℝ) F
    (fun i => (hF i).mono (Drift.sigma_le (hV i).measurableSet) le_rfl)
    fun i b => apply_cut (hV i).measurableSet (hV i).measurableSet subset_rfl (hF i) b

end PlanarDrift.DensTiles
