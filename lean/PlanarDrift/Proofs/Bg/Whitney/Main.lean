module

public import PlanarDrift.Statements.Bg.Whitney
public import PlanarDrift.Proofs.Bg.Whitney.Cover
public import Mathlib.Data.Int.Log

/-!
# Whitney squares of a bounded open set

Proof of `Bg.Whitney.Stmt` (node `b.whitney`, §8.2). The squares are the dyadic cubes of
the ported selection with `σ = 2`, carried from `Fin 2 → ℝ` to the Euclidean plane. New are the
bounded overlap of the doubled squares (16) and the two sums over the squares.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace Whitney

private theorem openSquare_toLp (c : Vec 2) (l : ℝ) :
    openSquare (WithLp.toLp 2 c) l = WithLp.ofLp ⁻¹' centeredAxisCube c (l / 2) := by
  ext x
  simp only [openSquare, centeredAxisCube, axisBox, mem_ofPred_eq, mem_preimage, mem_univ_pi,
    mem_Ioo, abs_sub_lt_iff]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem isOpen_openSquare_toLp (c : Vec 2) (l : ℝ) :
    IsOpen (openSquare (WithLp.toLp 2 c) l) := by
  rw [openSquare_toLp]
  exact (isOpen_centeredAxisCube _ _).preimage (PiLp.continuous_ofLp 2 _)

/-- In the doubled cube the distance to the complement is comparable to the side. -/
private theorem side_le_infDist_le {U : Set Plane} (hne : Uᶜ.Nonempty)
    (W : WhitneyCover (WithLp.toLp 2 ⁻¹' U : Set (Vec 2)) 2) (i : W.ι) {x : Plane}
    (hx : x ∈ openSquare (WithLp.toLp 2 (W.center i)) (2 * W.side i)) :
    W.side i ≤ Metric.infDist x Uᶜ ∧ Metric.infDist x Uᶜ ≤ 8 * W.side i := by
  have hℓ := W.side_pos i
  have hx' : ∀ j, |x j - W.center i j| < W.side i := fun j => by
    have h : |x j - W.center i j| < 2 * W.side i / 2 := hx j
    linarith
  constructor
  · refine (Metric.le_infDist hne).2 fun y hy => ?_
    have hy' : y.ofLp ∉ closedCenteredAxisCube (W.center i) (2 * W.side i) :=
      fun h => hy (W.closedDilate_subset i h)
    obtain ⟨j, hj⟩ : ∃ j, 2 * W.side i < |y j - W.center i j| := by
      by_contra h
      push Not at h
      refine hy' fun j _ => ?_
      have := abs_le.1 (h j)
      constructor <;> linarith
    have hxy : ‖x j - y j‖ ≤ dist x y := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) j
    rw [Real.norm_eq_abs] at hxy
    have h3 := abs_sub_le (y j) (x j) (W.center i j)
    rw [abs_sub_comm (y j) (x j)] at h3
    linarith [hx' j]
  · obtain ⟨y, hy, hyU⟩ := W.exists_not_mem i
    refine (Metric.infDist_le_dist_of_mem (y := WithLp.toLp 2 y) hyU).trans ?_
    have hxy : ∀ j, (x j - y j) ^ 2 ≤ (11 / 2 * W.side i) ^ 2 := fun j => by
      have h1 : y j ∈ Icc (W.center i j - (4 * 2 + 1) * W.side i / 2)
          (W.center i j + (4 * 2 + 1) * W.side i / 2) := hy j (mem_univ j)
      have h2 := abs_lt.1 (hx' j)
      apply sq_le_sq' <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    nlinarith [hxy 0, hxy 1]

/-- At a point only the cubes of four scales, and four of each scale, have their double. -/
private theorem encard_overlap_le {U : Set Plane} (hne : Uᶜ.Nonempty)
    (W : WhitneyCover (WithLp.toLp 2 ⁻¹' U : Set (Vec 2)) 2) (x : Plane) :
    {q ∈ range (fun i => (WithLp.toLp 2 (W.center i), W.side i)) |
      x ∈ openSquare q.1 (2 * q.2)}.encard ≤ (16 : ℕ) := by
  classical
  set d := Metric.infDist x Uᶜ
  set K := Int.log 2 d
  let k : ℤ → Fin 2 → ℤ := fun n j => ⌊x j / 2 ^ n - 1 / 2⌋
  let F : Finset (ℤ × (Fin 2 → ℤ)) := (Finset.Icc (K - 3) K).biUnion fun n =>
    (Fintype.piFinset fun j => Finset.Icc (k n j) (k n j + 1)).image (Prod.mk n)
  have hF : F.card ≤ 16 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun n _ => ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      have h2 : ∀ j, (Finset.Icc (k n j) (k n j + 1)).card = 2 := fun j => by
        rw [Int.card_Icc]; omega
      simp [Fintype.card_piFinset, h2]
    · have : (Finset.Icc (K - 3) K).card = 4 := by
        rw [Int.card_Icc]; omega
      omega
  let g : ℤ × (Fin 2 → ℤ) → Plane × ℝ := fun p =>
    (WithLp.toLp 2 (dyadicCenter p.1 p.2), 2 ^ p.1)
  have hsub : {q ∈ range (fun i => (WithLp.toLp 2 (W.center i), W.side i)) |
      x ∈ openSquare q.1 (2 * q.2)} ⊆ (F.image g : Set (Plane × ℝ)) := by
    rintro q ⟨⟨i, rfl⟩, hx⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(W.scale i, W.index i), ?_, rfl⟩)
    obtain ⟨hlow, hup⟩ := side_le_infDist_le hne W i hx
    change (2 : ℝ) ^ W.scale i ≤ d at hlow
    change d ≤ 8 * (2 : ℝ) ^ W.scale i at hup
    have hp := dyadicSide_pos (W.scale i)
    have hd : 0 < d := hp.trans_le hlow
    have hnK : W.scale i ≤ K :=
      (Int.zpow_le_iff_le_log one_lt_two hd).1 (by simpa using hlow)
    have hKn : K ≤ W.scale i + 3 := by
      have h1 : (2 : ℝ) ^ K ≤ d := by
        simpa using Int.zpow_log_le_self (b := 2) one_lt_two hd
      have h2 : (2 : ℝ) ^ (W.scale i + 3) = 8 * 2 ^ W.scale i := by
        rw [zpow_add₀ two_ne_zero]; norm_num [mul_comm]
      exact (zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (h2 ▸ h1.trans hup)
    refine Finset.mem_biUnion.2 ⟨W.scale i, Finset.mem_Icc.2 ⟨by omega, hnK⟩,
      Finset.mem_image.2 ⟨W.index i, Fintype.mem_piFinset.2 fun j => ?_, rfl⟩⟩
    have hxj : |x j - ((W.index i j : ℝ) + 1 / 2) * 2 ^ W.scale i| < 2 ^ W.scale i := by
      have h : |x j - W.center i j| < 2 * W.side i / 2 := hx j
      rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
    obtain ⟨h1, h2⟩ := abs_lt.1 hxj
    set t := x j / 2 ^ W.scale i with ht
    have hxt : x j = t * 2 ^ W.scale i := by rw [ht]; field_simp
    rw [hxt] at h1 h2
    have a : (W.index i j : ℝ) - 1 / 2 < t := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      linarith
    have b : t < (W.index i j : ℝ) + 3 / 2 := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      linarith
    have k1 : k (W.scale i) j ≤ W.index i j := by
      have : k (W.scale i) j < W.index i j + 1 :=
        Int.floor_lt.2 (by push_cast; linarith)
      omega
    have k2 : W.index i j - 1 ≤ k (W.scale i) j :=
      Int.le_floor.2 (by push_cast; linarith)
    exact Finset.mem_Icc.2 ⟨k1, by omega⟩
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans hF

end Whitney

open Whitney

/-- `b.whitney`: Whitney squares of a bounded open set (§8.2). -/
theorem Bg.Whitney.proof : Bg.Whitney.Stmt := by
  refine ⟨16, fun U hU hb => ?_⟩
  have hne : Uᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ Plane hb
  have hE : IsOpen (WithLp.toLp 2 ⁻¹' U : Set (Vec 2)) := hU.preimage (PiLp.continuous_toLp 2 _)
  have hEb : Bornology.IsBounded (WithLp.toLp 2 ⁻¹' U : Set (Vec 2)) :=
    ((PiLp.lipschitzWith_ofLp 2 fun _ : Fin 2 => ℝ).isBounded_image hb).subset
      fun v hv => ⟨WithLp.toLp 2 v, hv, rfl⟩
  obtain ⟨W⟩ := Whitney.exists_whitneyCover two_pos hE hEb one_le_two
  set S := range (fun i => (WithLp.toLp 2 (W.center i), W.side i)) with hS
  have hfour : ∀ q ∈ S, openSquare q.1 (4 * q.2) ⊆ U := by
    rintro q ⟨i, rfl⟩ x hx
    rw [openSquare_toLp] at hx
    exact W.dilate_subset (c := 4) (by norm_num) i hx
  have htwo : ∀ q ∈ S, openSquare q.1 (2 * q.2) ⊆ U := by
    intro q hq x hx
    refine hfour q hq fun j => (hx j).trans_le ?_
    obtain ⟨i, rfl⟩ := hq
    have := W.side_pos i
    dsimp only
    linarith
  have hdisj : S.PairwiseDisjoint (fun q => openSquare q.1 q.2) := by
    rintro q ⟨i, rfl⟩ q' ⟨j, rfl⟩ hqq
    have hij : i ≠ j := fun h => hqq (h ▸ rfl)
    simp only [Function.onFun, openSquare_toLp]
    refine Disjoint.preimage _ ?_
    simpa only [WhitneyCover.cube] using W.cube_pairwise_disjoint hij
  have hopen : ∀ q ∈ S, ∀ l, IsOpen (openSquare q.1 l) := by
    rintro q ⟨i, rfl⟩ l
    exact isOpen_openSquare_toLp _ _
  have hnull : volume (U \ ⋃ q ∈ S, openSquare q.1 q.2) = 0 := by
    have h1 : U \ ⋃ q ∈ S, openSquare q.1 q.2 = WithLp.ofLp ⁻¹'
        ((WithLp.toLp 2 ⁻¹' U : Set (Vec 2)) \ ⋃ i, W.cube i) := by
      rw [hS, biUnion_range]
      simp only [openSquare_toLp, preimage_sdiff, preimage_iUnion]
      rfl
    rw [h1, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage]
    · exact W.volume_diff_iUnion_cube_eq_zero
    · exact (hE.measurableSet.diff
        (MeasurableSet.iUnion W.measurableSet_cube)).nullMeasurableSet
  have hover : ∀ x, {q ∈ S | x ∈ openSquare q.1 (2 * q.2)}.encard ≤ (16 : ℕ) :=
    encard_overlap_le hne W
  have hcount : S.Countable := countable_range _
  refine ⟨S, hcount, ?_, hdisj, hnull, hover, fun f hf => ?_⟩
  · intro q hq
    refine ⟨?_, hfour q hq, ?_⟩
    all_goals obtain ⟨i, rfl⟩ := hq
    · exact W.side_pos i
    · exact fun x hx => side_le_infDist_le hne W i hx
  have : Countable S := hcount.to_subtype
  constructor
  · rw [← lintegral_iUnion (fun q : S => (hopen q.1 q.2 _).measurableSet) hdisj.subtype]
    refine setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [sdiff_eq_empty.2 (iUnion_subset fun q : S => ?_), measure_empty]
      intro x hx
      refine htwo q.1 q.2 fun j => (hx j).trans_le ?_
      have : 0 ≤ q.1.2 := by
        obtain ⟨i, hi⟩ := q.2
        rw [← hi]
        exact (W.side_pos i).le
      linarith
    · rwa [biUnion_eq_iUnion] at hnull
  · have hmeas : ∀ q : S, MeasurableSet (openSquare q.1.1 (2 * q.1.2)) :=
      fun q => (hopen q.1 q.2 _).measurableSet
    have h1 : ∀ q : S, ∫⁻ x in openSquare q.1.1 (2 * q.1.2), f x =
        ∫⁻ x in U, (openSquare q.1.1 (2 * q.1.2)).indicator f x := fun q => by
      rw [lintegral_indicator (hmeas q), Measure.restrict_restrict_of_subset (htwo q.1 q.2)]
    rw [tsum_congr h1, ← lintegral_tsum fun q => hf.indicator (hmeas q),
      ← lintegral_const_mul'' _ hf]
    refine lintegral_mono fun x => ?_
    set T : Set S := {q | x ∈ openSquare q.1.1 (2 * q.1.2)}
    have h2 : ∀ q : S, (openSquare q.1.1 (2 * q.1.2)).indicator f x =
        T.indicator (fun _ => f x) q := fun q => by
      by_cases h : x ∈ openSquare q.1.1 (2 * q.1.2)
      · rw [indicator_of_mem h, indicator_of_mem (show q ∈ T from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ T from h)]
    rw [tsum_congr h2, ← tsum_subtype T fun _ => f x, ENNReal.tsum_set_const]
    have h3 : T.encard ≤ (16 : ℕ) := by
      rw [← Subtype.val_injective.encard_image T]
      refine (encard_le_encard ?_).trans (hover x)
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
    gcongr
    simpa only [ENat.toENNReal_coe] using ENat.toENNReal_le.2 h3

end PlanarDrift
