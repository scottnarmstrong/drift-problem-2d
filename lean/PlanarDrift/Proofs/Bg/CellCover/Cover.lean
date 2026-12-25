module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Bg.Triadic.Cells
import PlanarDrift.Proofs.Elliptic.NormsApi

/-! `Bg.CellCover.Stmt` (node (4.12),; the covering used by
`Good.DirichletCompact`, for §13.3): the domain without its boundary layer is covered up to a null
set by finitely many triadic squares `W` with `4W ⊆ U`, and the cells of `W` of one generation are
the sets over which one averages. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.CellCover

/-- The cells of generation `i` of a square are pairwise disjoint. -/
private lemma pairwise_cell {z : Plane} {l : ℝ} (hl : 0 < l) (i : ℕ) :
    Pairwise fun k k' => Disjoint (cell z l i k) (cell z l i k') := by
  have h := ((Bg.Cells.proof z l hl).1 (3 ^ i) (by positivity)).1
  push_cast at h
  exact h

private lemma volume_cell_ne_zero {z : Plane} {l : ℝ} (hl : 0 < l) (i : ℕ)
    (k : Fin 2 → Fin (3 ^ i)) : volume (cell z l i k) ≠ 0 := by
  have h := (((Bg.Cells.proof z l hl).1 (3 ^ i) (by positivity)).2.1 k).2
  push_cast at h
  intro h0
  have h1 : volume.real (cell z l i k) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  have h2 : 0 < (l / 3 ^ i) ^ 2 := by positivity
  exact h2.ne' (h.symm.trans h1)

/-- The cells of generation `n` of the unit square cover it up to a null set. -/
private lemma volume_unit_compl (n : ℕ) :
    volume (openSquare 0 1 \ ⋃ k, cell 0 1 n k) = 0 := by
  have h := ((Bg.Cells.proof 0 1 one_pos).1 (3 ^ n) (by positivity)).2.2
  push_cast at h
  exact h

/-- A square `W` of side `ℓ` which contains a point at distance at least `8ℓ` from `Uᶜ` has
`4W ⊆ U`. -/
private lemma four_mul_subset {U : Set Plane} {y x : Plane} {l t : ℝ} (hl : 0 < l)
    (hlt : 8 * l ≤ t) (hx : x ∈ openSquare y l) (ht : t ≤ Metric.infDist x Uᶜ) :
    openSquare y (4 * l) ⊆ U := by
  intro z hz
  refine Metric.ball_infDist_compl_subset (x := x) ?_
  have key : ∀ i, |z i - x i| < 5 / 2 * l := by
    intro i
    have h1 := abs_lt.1 (hz i)
    have h2 := abs_lt.1 (hx i)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have sq : ∀ i, dist (z i) (x i) ^ 2 ≤ (5 / 2 * l) ^ 2 := fun i => by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (key i).le 2
  have hd : dist z x < 4 * l := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_two]
    nlinarith only [sq 0, sq 1, mul_pos hl hl]
  exact Metric.mem_ball.2 (lt_of_lt_of_le hd (by linarith))

end PlanarDrift.CellCover

namespace PlanarDrift

open CellCover

/-- The covering of a domain in the unit square by cells (node (4.12), for §13.3). -/
theorem Bg.CellCover.proof : Bg.CellCover.Stmt := by
  classical
  intro U hUo hU1 t ht
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < t / 8 by positivity)
    (show (1 / 3 : ℝ) < 1 by norm_num)
  set l : ℝ := 1 / 3 ^ n with hl_def
  have hl : 0 < l := by positivity
  have hlt : 8 * l ≤ t := by
    rw [div_pow, one_pow, ← hl_def] at hn
    linarith
  set y : (Fin 2 → Fin (3 ^ n)) → Plane := fun k => subCentre 0 1 (3 ^ n) k with hy_def
  have hW : ∀ k, cell 0 1 n k = openSquare (y k) l := fun _ => rfl
  set S := Finset.univ.filter fun k => openSquare (y k) (4 * l) ⊆ U with hS_def
  have hS : ∀ k ∈ S, openSquare (y k) (4 * l) ⊆ U := fun k hk => (Finset.mem_filter.1 hk).2
  have hWU : ∀ k ∈ S, openSquare (y k) l ⊆ U := fun k hk =>
    Subset.trans (show openSquare (y k) l ⊆ openSquare (y k) (4 * l) from
      fun x hx i => (hx i).trans_le (by linarith)) (hS k hk)
  have hWd : ∀ k k', k ≠ k' → Disjoint (openSquare (y k) l) (openSquare (y k') l) :=
    fun k k' h => pairwise_cell one_pos n h
  refine ⟨l, S.card, hl, Nat.cast_nonneg _, fun i => ?_⟩
  set e := (Fintype.equivFin (S × (Fin 2 → Fin (3 ^ i)))).symm with he_def
  set E : Fin (Fintype.card (S × (Fin 2 → Fin (3 ^ i)))) → Set Plane :=
    fun j => cell (y (e j).1) l i (e j).2 with hE_def
  refine ⟨_, E, fun j => ⟨(Norms.isOpen_openSquare _ _).measurableSet, ?_,
    volume_cell_ne_zero hl i _⟩, ?_, ?_⟩
  · exact (Norms.cell_subset hl i _).trans (hWU _ (e j).1.2)
  · intro j j' hj
    have hne : e j ≠ e j' := e.injective.ne hj
    by_cases h1 : (e j).1 = (e j').1
    · have h2 : (e j).2 ≠ (e j').2 := fun h2 => hne (Prod.ext h1 h2)
      simp only [hE_def, ← h1]
      exact pairwise_cell hl i h2
    · exact (hWd _ _ (Subtype.coe_injective.ne h1)).mono (Norms.cell_subset hl i _)
        (Norms.cell_subset hl i _)
  intro φ A hφ hA
  set g : Plane → ℝ := fun x => ∑ j, (E j).indicator (fun _ => ⨍ z in E j, φ z) x with hg_def
  -- the sum over the sets, by squares
  have hg : ∀ x, g x = ∑ k : S, cellMean (y k) l i φ x := by
    intro x
    simp only [hg_def, hE_def, cellMean]
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp e fun p : S × (Fin 2 → Fin (3 ^ i)) =>
      (cell (y p.1) l i p.2).indicator (fun _ => ⨍ z in cell (y p.1) l i p.2, φ z) x
  have hz : ∀ (k : S) (x), x ∉ openSquare (y k) l → cellMean (y k) l i φ x = 0 :=
    fun k x hx => Finset.sum_eq_zero fun k' _ =>
      indicator_of_notMem (fun h => hx (Norms.cell_subset hl i k' h)) _
  set f : Plane → ℝ := fun x => φ x - g x with hf_def
  change eLpNorm f 2 (volume.restrict U) ≤ _
  set V : Set Plane := ⋃ k : S, openSquare (y k) l with hV_def
  have hVm : MeasurableSet V :=
    MeasurableSet.iUnion fun _ => (Norms.isOpen_openSquare _ _).measurableSet
  -- the split into the rest and the squares
  have hsplit : f = Vᶜ.indicator f + ∑ k : S, (openSquare (y k) l).indicator f := by
    have hVsum : V.indicator f = ∑ k : S, (openSquare (y k) l).indicator f := by
      have h := Finset.indicator_biUnion (Finset.univ : Finset S)
        (fun k : S => openSquare (y k) l) (f := f)
        (fun k _ k' _ h => hWd _ _ (Subtype.coe_injective.ne h))
      simp only [Finset.mem_univ, iUnion_true] at h
      rw [hV_def, h]
      ext x
      rw [Finset.sum_apply]
    rw [← hVsum, add_comm, indicator_self_add_compl]
  -- the rest
  have hrest : eLpNorm (Vᶜ.indicator f) 2 (volume.restrict U) ≤
      eLpNorm φ 2 (volume.restrict {x ∈ U | Metric.infDist x Uᶜ < t}) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hVm.compl, Measure.restrict_restrict hVm.compl]
    have e1 : eLpNorm f 2 (volume.restrict (Vᶜ ∩ U)) =
        eLpNorm φ 2 (volume.restrict (Vᶜ ∩ U)) := by
      refine eLpNorm_congr_ae ((ae_restrict_iff' (hVm.compl.inter hUo.measurableSet)).2
        (ae_of_all _ fun x hx => ?_))
      have : g x = 0 := by
        rw [hg]
        exact Finset.sum_eq_zero fun k _ => hz k x fun h => hx.1 (mem_iUnion.2 ⟨k, h⟩)
      simp only [hf_def, this, sub_zero]
    rw [e1]
    refine eLpNorm_mono_measure _ (Measure.restrict_mono_ae ?_)
    refine ae_le_set.2 (measure_mono_null ?_ (volume_unit_compl n))
    rintro x ⟨⟨hxV, hxU⟩, hxL⟩
    refine ⟨hU1 hxU, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [hW] at hk
    have hd : t ≤ Metric.infDist x Uᶜ := le_of_not_gt fun h => hxL ⟨hxU, h⟩
    have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, four_mul_subset hl hlt hk hd⟩
    exact hxV (mem_iUnion.2 ⟨⟨k, hkS⟩, hk⟩)
  -- one square
  have hsq : ∀ k : S, eLpNorm ((openSquare (y k) l).indicator f) 2 (volume.restrict U) ≤ A := by
    intro k
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ((Norms.isOpen_openSquare _ _).measurableSet),
      Measure.restrict_restrict_of_subset (hWU _ k.2)]
    refine le_of_eq_of_le (eLpNorm_congr_ae
      ((ae_restrict_iff' (Norms.isOpen_openSquare _ _).measurableSet).2
        (ae_of_all _ fun x hx => ?_))) (hA (y k) (hS _ k.2))
    have : g x = cellMean (y k) l i φ x := by
      rw [hg]
      refine Finset.sum_eq_single k (fun k' _ h => hz k' x fun h' => ?_) (by simp)
      exact (hWd _ _ (Subtype.coe_injective.ne h)).notMem_of_mem_left h' hx
    simp only [hf_def, this]
  calc eLpNorm f 2 (volume.restrict U)
      = eLpNorm (Vᶜ.indicator f + ∑ k : S, (openSquare (y k) l).indicator f) 2
          (volume.restrict U) := by rw [← hsplit]
    _ ≤ eLpNorm (Vᶜ.indicator f) 2 (volume.restrict U) +
          eLpNorm (∑ k : S, (openSquare (y k) l).indicator f) 2 (volume.restrict U) :=
        eLpNorm_add_le one_le_two
    _ ≤ eLpNorm φ 2 (volume.restrict {x ∈ U | Metric.infDist x Uᶜ < t}) +
          ∑ _k : S, A := by
        refine add_le_add hrest ((eLpNorm_sum_le one_le_two).trans ?_)
        exact Finset.sum_le_sum fun k _ => hsq k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_natCast]

end PlanarDrift

end
